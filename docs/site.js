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
