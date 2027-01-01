(function () {
  'use strict';

  /* ── background: deterministic RV64 objdump-style listing ── */
  (function () {
    var host = document.getElementById('disasm-bg');
    if (!host) return;
    var seed = 0x5eed;
    function rnd() { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x7fffffff; }
    function pick(a) { return a[(rnd() * a.length) | 0]; }
    function hex(n, w) { var h = n.toString(16); while (h.length < w) h = '0' + h; return h; }
    var R = ['a0','a1','a2','a3','a4','a5','t0','t1','t2','s0','s1','ra','sp'];
    var FN = ['sum','memcpy','checked_add','vec_push','bounds_ok','fib','strlen','hash_u64','load_cap','main'];
    var OPS = [
      function () { return 'add     ' + pick(R) + ',' + pick(R) + ',' + pick(R); },
      function () { return 'addi    ' + pick(R) + ',' + pick(R) + ',' + (((rnd() * 64) | 0) - 16); },
      function () { return 'ld      ' + pick(R) + ',' + (((rnd() * 8) | 0) * 8) + '(' + pick(R) + ')'; },
      function () { return 'sd      ' + pick(R) + ',' + (((rnd() * 8) | 0) * 8) + '(' + pick(R) + ')'; },
      function () { return 'lw      ' + pick(R) + ',' + (((rnd() * 8) | 0) * 4) + '(' + pick(R) + ')'; },
      function () { return 'slli    ' + pick(R) + ',' + pick(R) + ',' + ((rnd() * 4) | 0); },
      function () { return 'mv      ' + pick(R) + ',' + pick(R); },
      function () { return 'bltu    ' + pick(R) + ',' + pick(R) + ',' + hex(0x10400 + ((rnd() * 0x400) | 0) * 2, 5); },
      function () { return 'beqz    ' + pick(R) + ',' + hex(0x10400 + ((rnd() * 0x400) | 0) * 2, 5); },
      function () { return 'li      ' + pick(R) + ',' + ((rnd() * 256) | 0); },
      function () { return 'sltu    ' + pick(R) + ',' + pick(R) + ',' + pick(R); },
      function () { return 'jal     ra,' + hex(0x10400 + ((rnd() * 0x400) | 0) * 2, 5) + ' <' + pick(FN) + '>'; },
      function () { return 'ret'; }
    ];
    function build() {
      seed = 0x5eed;
      var colW = 46, lh = 11 * 1.55, cw = 6.6;
      var cols = Math.max(1, Math.ceil(Math.min(innerWidth, 1440) / (colW * cw)));
      var rows = Math.ceil(innerHeight / lh) + 2;
      var addr = 0x10390, html = '';
      for (var c = 0; c < cols; c++) {
        var out = [];
        for (var r = 0; r < rows; r++) {
          if (r === 0 || rnd() < 0.05) {
            if (r) { out.push(''); r++; }
            out.push('<span class="l">' + hex(addr, 16) + ' &lt;' + pick(FN) + '&gt;:</span>'); continue;
          }
          var compressed = rnd() < 0.3;
          var enc = compressed ? hex((rnd() * 0xffff) | 0, 4) + '    ' : hex((rnd() * 0xffffffff) >>> 0, 8);
          out.push('<span class="a">   ' + hex(addr, 5) + ':</span>  ' + enc + '  ' + pick(OPS)());
          addr += compressed ? 2 : 4;
        }
        html += '<div>' + out.join('\n') + '</div>';
      }
      host.innerHTML = html;
    }
    build();
    var t; addEventListener('resize', function () { clearTimeout(t); t = setTimeout(build, 200); });
  })();

  /* ── chrome: progress, menu ── */
  var bar = document.getElementById('scroll-progress');
  function onScroll() {
    var h = document.documentElement.scrollHeight - innerHeight;
    bar.style.width = (h > 0 ? (scrollY / h) * 100 : 0) + '%';
  }
  addEventListener('scroll', onScroll, { passive: true }); onScroll();

  var menu = document.querySelector('.nav-menu'), sheet = document.getElementById('nav-sheet');
  menu.addEventListener('click', function () {
    var open = sheet.classList.toggle('open');
    menu.setAttribute('aria-expanded', open ? 'true' : 'false');
  });
  sheet.querySelectorAll('a').forEach(function (a) {
    a.addEventListener('click', function () { sheet.classList.remove('open'); menu.setAttribute('aria-expanded', 'false'); });
  });
})();

/* Dot-matrix headings: the real text stays in the DOM (transparent) and a canvas
 * redraws each glyph, at its laid-out position, as a grid of round dots. */
(function () {
  var PITCH = .026, MIN = 2, PAD = 6;
  var heads = document.querySelectorAll('[data-dots]');
  if (!heads.length) return;
  function draw(h) {
    var cv = h._cv || (h._cv = h.appendChild(document.createElement('canvas')));
    cv.setAttribute('aria-hidden', 'true');
    var cs = getComputedStyle(h), px = parseFloat(cs.fontSize), cell = Math.max(MIN, Math.round(px * PITCH));
    var dpr = Math.min(window.devicePixelRatio || 1, 3), box = h.getBoundingClientRect();
    var cols = Math.ceil((box.width + 2 * PAD) / cell), rows = Math.ceil((box.height + 2 * PAD + px * .2) / cell);
    cv.width = cols * cell * dpr; cv.height = rows * cell * dpr;
    cv.style.cssText = 'left:' + -PAD + 'px;top:' + -PAD + 'px;width:' + cols * cell + 'px;height:' + rows * cell + 'px';
    var tiny = document.createElement('canvas'); tiny.width = cols; tiny.height = rows;
    var t = tiny.getContext('2d', { willReadFrequently: true });
    t.scale(1 / cell, 1 / cell);
    t.font = cs.fontWeight + ' ' + px + 'px ' + cs.fontFamily;
    var asc = t.measureText('H').fontBoundingBoxAscent, walk = document.createTreeWalker(h, NodeFilter.SHOW_TEXT), n, r = document.createRange();
    while ((n = walk.nextNode())) {
      t.fillStyle = getComputedStyle(n.parentNode).color;
      for (var i = 0; i < n.length; i++) {
        if (!n.data[i].trim()) continue;
        r.setStart(n, i); r.setEnd(n, i + 1);
        var b = r.getBoundingClientRect();
        t.fillText(n.data[i], b.left - box.left + PAD, b.top - box.top + PAD + asc);
      }
    }
    var d = t.getImageData(0, 0, cols, rows).data, c = cv.getContext('2d');
    c.scale(dpr, dpr);
    for (var y = 0; y < rows; y++) for (var x = 0; x < cols; x++) {
      var k = (y * cols + x) * 4;
      if (d[k + 3] < 128) continue;
      c.fillStyle = 'rgb(' + d[k] + ',' + d[k + 1] + ',' + d[k + 2] + ')';
      c.beginPath(); c.arc((x + .5) * cell, (y + .5) * cell, cell * .45, 0, 6.2832); c.fill();
    }
    h.classList.add('dotted');
  }
  // Draw each section once as it approaches the viewport.
  var observer = window.IntersectionObserver && new IntersectionObserver(function (entries) {
    entries.forEach(function (entry) {
      if (!entry.isIntersecting) return;
      draw(entry.target);
      observer.unobserve(entry.target);
    });
  }, { rootMargin: '200px 0px' });

  function refresh() {
    heads.forEach(function (h) {
      if (!observer || h.matches('h1')) {
        draw(h);
        return;
      }
      // Use the CSS dots until the canvas matches the new text layout.
      if (h._cv) {
        h._cv.remove();
        h._cv = null;
        h.classList.remove('dotted');
      }
      observer.observe(h);
    });
  }
  refresh();
  if (!document.fonts.check('700 64px "Space Grotesk"')) document.fonts.ready.then(refresh);
  var w = innerWidth;
  addEventListener('resize', function () { if (innerWidth !== w) { w = innerWidth; refresh(); } });
})();
