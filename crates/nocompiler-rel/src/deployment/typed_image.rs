//! An explicitly supplied typed source is checked by the normal assembly
//! pipeline. This adapter only compares instruction bytes. In particular,
//! matching bytes are not a transport proof to a different placement.
use crate::{
    deployment::{image, relocatable as object},
    equivalence::Side,
};
use nocompiler_format::relocatable::Isa;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

pub(crate) fn source(selector: &str, file: &str) -> Result<String, String> {
    let name = if let Some(obj) = object::selector(selector) {
        obj.function
    } else {
        let (path, name) = selector.split_once(':').ok_or("expected FILE:FUNCTION")?;
        if image::elf_path(selector) != Some(path) || name.contains(':') || name.is_empty() {
            return Err("typed image inputs must select whole named functions".into());
        }
        name
    };
    if !file.ends_with(".s") || file.contains([':', ',']) || name.contains([',', ':']) {
        return Err("expected --require-typed=LEFT.s,RIGHT.s".into());
    }
    Ok(format!("{file}:{name}"))
}

fn bytes(s: &Side) -> Result<Vec<u8>, String> {
    if s.size == 0 || !s.callees.is_empty() {
        return Err("typed image comparison requires a nonempty standalone function".into());
    }
    let start = s.entry.checked_sub(s.base).ok_or("invalid entry")?;
    let end = start.checked_add(s.size).ok_or("function range overflow")?;
    if start % 4 != 0 || end % 4 != 0 {
        return Err("expected whole instruction words".into());
    }
    let words = s
        .words
        .get((start / 4) as usize..(end / 4) as usize)
        .ok_or("typed function outside image")?;
    Ok(words.iter().flat_map(|w| w.to_le_bytes()).collect())
}

pub(crate) fn check(selector: &str, s: &Side) -> Result<Value, String> {
    if s.export.is_none() {
        return Err(format!("{selector}: missing typed export for {}", s.src));
    }
    let expected = bytes(s)?;
    let machine = if crate::isa::aarch64::is_a64(s) {
        Isa::AArch64
    } else {
        Isa::Rv64
    };
    let digest = if let Some(obj) = object::selector(selector) {
        let data = object::read(obj.file)?;
        let found = object::locate(&data, &obj)?;
        if !found.function.relocations.is_empty() {
            return Err(format!("{selector}: unresolved section relocations"));
        }
        if found.object.isa != machine
            || found.function.name != s.func
            || found.function.bytes != expected
        {
            return Err(format!("{selector}: typed function bytes or target differ"));
        }
        format!("{:x}", Sha256::digest(data))
    } else {
        let selected = image::elf_side(selector).ok_or("expected a named ELF function")??;
        let found = image::enclosing_function(&selected)?;
        if selected.entry != found.entry
            || selected.size != found.size
            || selected.func != found.func
        {
            return Err(format!("{selector}: expected the complete named function"));
        }
        if found.func != s.func
            || crate::isa::armv7em::is_thumb(&found)
            || crate::isa::aarch64::is_a64(&found) != (machine == Isa::AArch64)
            || bytes(&found)? != expected
        {
            return Err(format!("{selector}: typed function bytes or target differ"));
        }
        found.elf_sha256
    };
    let source = object::read(&s.src)?;
    Ok(
        json!({"selector":selector, "typed_source_sha256":format!("{:x}",Sha256::digest(source)), "sha256":digest, "function_sha256":format!("{:x}",Sha256::digest(&expected)),
        "typed_source":s.src, "proof_entry":s.entry, "size":s.size}),
    )
}
