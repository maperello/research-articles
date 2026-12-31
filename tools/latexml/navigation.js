(function () {
  var nav = document.getElementById('toc');
  if (!nav) return;
  var root = document.documentElement;
  root.classList.add('has-nav');
  var button = document.createElement('button');
  button.className = 'toc-button';
  button.type = 'button';
  button.textContent = '\u2630 ' + nav.querySelector('.ltx_title_contents').textContent.trim();
  button.setAttribute('aria-controls', 'toc');
  function open(state) {
    root.classList.toggle('nav-open', state);
    button.setAttribute('aria-expanded', String(state));
  }
  open(false);
  button.addEventListener('click', function () { open(!root.classList.contains('nav-open')); });
  document.body.insertBefore(button, document.body.firstChild);
  document.addEventListener('keydown', function (e) {
    if (e.key === 'Escape' && root.classList.contains('nav-open')) { open(false); button.focus(); }
  });
  document.addEventListener('click', function (e) {
    if (e.target.closest('#toc a') || !e.target.closest('#toc, .toc-button')) open(false);
  });

  // Mark the section being read and keep it visible in the menu.
  var items = Array.prototype.map.call(nav.querySelectorAll('a[href^="#"]'), function (a) {
    return { link: a, target: document.getElementById(a.getAttribute('href').slice(1)) };
  }).filter(function (i) { return i.target; });
  var current = null, waiting = false;
  function update() {
    waiting = false;
    var found = null;
    items.forEach(function (i) { if (i.target.getBoundingClientRect().top <= 40) found = i; });
    if (window.innerHeight + window.scrollY >= root.scrollHeight - 2) found = items[items.length - 1];
    if (found === current) return;
    if (current) current.link.removeAttribute('aria-current');
    current = found;
    if (!found) return;
    found.link.setAttribute('aria-current', 'location');
    var box = nav.getBoundingClientRect(), r = found.link.getBoundingClientRect();
    if (r.top < box.top + 40 || r.bottom > box.bottom - 40) nav.scrollTop += r.top - box.top - box.height / 3;
  }
  function request() { if (!waiting) { waiting = true; requestAnimationFrame(update); } }
  window.addEventListener('scroll', request, { passive: true });
  window.addEventListener('resize', request);
  update();
})();
