// A Socratic layer for an explainer page, after Jane Street's socratic-tutor skill
// (github.com/janestreet/agent_skills): a short diagnostic, one question at a time, narrower
// questions instead of answers when the reader is wrong, a devil's-advocate follow-up when they
// are right, spaced review of earlier ideas, a final assessment, and a skill map whose levels
// are earned across independent checks.
//
// The page provides `<script type="application/json" id="tutor-data">` with
//   { key, topic, target, skills: [{id, name}], questions: [{id, skill, role, prompt, choices,
//     answer, nudges, explain, devil}] }
// where role is "diag" (placement), "check" (inline, right after the section) or "pool"
// (review and final assessment), and slots `<div class="tutor-slot" data-mode="...">` with
// mode diagnostic | check (data-q) | review | final. Sections carry data-skill for the focus.
(function () {
  const data = JSON.parse(document.getElementById('tutor-data').textContent);
  const Q = Object.fromEntries(data.questions.map(q => [q.id, q]));
  const KEY = 'tutor:' + data.key;
  const TARGET = data.target || 4;
  const NAMES = ['unaware', 'heard of it', 'can follow along', 'can do with help', 'can do independently', 'can teach it'];

  let state = load();
  function fresh() { return { hist: {}, answered: {}, due: [], diagDone: false }; }
  function load() { try { return Object.assign(fresh(), JSON.parse(localStorage.getItem(KEY)) || {}); } catch { return fresh(); } }
  function save() { localStorage.setItem(KEY, JSON.stringify(state)); renderMap(); }

  // ---- Levels: earned, never given --------------------------------------------------------
  // 1-2 from the diagnostic; 3 after a correct check; 4 after two correct answers, at least one
  // unprompted (review or final); 5 after that plus a correct devil's-advocate answer and a
  // correct final question. A failed unprompted answer since the last success costs a level.
  function level(skill) {
    const h = state.hist[skill] || [];
    if (!h.length) return 0;
    const diag = h.filter(e => e.role === 'diag');
    let lvl = diag.length ? (diag.some(e => e.ok) ? 2 : 1) : 0;
    const oks = h.filter(e => e.ok && e.role !== 'diag');
    if (oks.some(e => e.role === 'check')) lvl = Math.max(lvl, 3);
    if (oks.length >= 2 && oks.some(e => e.unprompted)) lvl = Math.max(lvl, 4);
    if (lvl === 4 && h.some(e => e.devil) && oks.some(e => e.role === 'final')) lvl = 5;
    const unprompted = h.filter(e => e.unprompted);
    const last = unprompted[unprompted.length - 1];
    if (last && !last.ok) lvl = Math.max(1, lvl - 1);
    return lvl;
  }
  function record(q, role, ok, extra) {
    const skills = q.skill === '*' ? data.skills.map(s => s.id) : [q.skill];
    for (const s of skills) {
      (state.hist[s] = state.hist[s] || []).push(Object.assign({ q: q.id, role, ok, unprompted: role === 'review' || role === 'final' }, extra));
    }
  }

  // ---- One question card ------------------------------------------------------------------
  // Wrong: a narrower question, never the answer, until the nudges run out; then the
  // explanation, and the idea goes into the review queue. Right: sometimes "are you sure?".
  function ask(host, q, role, onDone) {
    let attempts = 0, finished = false;
    host.innerHTML = '';
    const p = el('p', 'q'); p.innerHTML = q.prompt; host.append(p);
    const body = el('div'); host.append(body);
    const talk = el('div'); host.append(talk);
    const foot = el('div', 'foot'); host.append(foot);
    const tell = el('button', 'link'); tell.textContent = 'Just tell me';
    foot.append(tell, el('span'));
    tell.onclick = () => { if (!finished) finish(false, true); };

    let buttons = [];
    if (q.choices) {
      const box = el('div', 'choices');
      q.choices.forEach((c, i) => {
        const b = el('button', 'choice'); b.innerHTML = c; b.onclick = () => submit(i, b); box.append(b); buttons.push(b);
      });
      body.append(box);
    } else {
      const row = el('div', 'numrow');
      const inp = el('input'); inp.type = 'text'; inp.placeholder = 'your answer'; inp.autocomplete = 'off';
      const go = el('button', 'next'); go.textContent = 'Check';
      row.append(inp, go); body.append(row);
      const fire = () => { if (inp.value.trim()) submit(inp.value.trim(), null); };
      go.onclick = fire; inp.onkeydown = e => { if (e.key === 'Enter') fire(); };
    }

    function correct(v) {
      if (q.choices) return v === q.answer;
      const n = Number(String(v).replace(/[,\s_]/g, ''));
      return Array.isArray(q.answer) ? q.answer.some(a => Math.abs(n - a) <= (q.tol || 0)) : Math.abs(n - q.answer) <= (q.tol || 0);
    }
    function submit(v, btn) {
      if (finished) return;
      if (correct(v)) {
        if (btn) btn.classList.add('right');
        buttons.forEach(b => b.disabled = true);
        if (q.devil && role !== 'diag') return devil();
        return finish(true, false);
      }
      attempts++;
      if (btn) { btn.classList.add('wrong'); btn.disabled = true; }
      const nudges = q.nudges || [];
      if (role === 'diag' || attempts > nudges.length) return finish(false, false);
      say('nudge', 'Not quite.', nudges[attempts - 1]);
    }
    function devil() {
      const d = q.devil;
      say('devil', 'Are you sure?', d.prompt);
      const box = el('div', 'choices'); box.style.marginTop = '10px';
      d.choices.forEach((c, i) => {
        const b = el('button', 'choice'); b.innerHTML = c;
        b.onclick = () => {
          [...box.children].forEach(x => x.disabled = true);
          const ok = i === d.answer;
          b.classList.add(ok ? 'right' : 'wrong');
          if (!ok) box.children[d.answer].classList.add('right');
          finish(true, false, ok);
        };
        box.append(b);
      });
      talk.append(box);
    }
    function finish(ok, told, devilOk) {
      finished = true;
      buttons.forEach(b => b.disabled = true);
      if (!ok && q.choices && buttons[q.answer]) buttons[q.answer].classList.add('right');
      if (!ok && !q.choices) say('nudge', 'The answer:', String(q.answerText || q.answer));
      const exp = (devilOk === false && q.devil.explain) ? q.devil.explain : q.explain;
      say(ok ? 'ok' : 'nudge', ok ? (devilOk === false ? 'Right first time, but not under pressure.' : 'Yes.') : (told ? 'Here it is.' : 'Here is why.'), exp);
      record(q, role, ok && !told, { devil: devilOk === true });
      state.answered[q.id] = ok && !told ? 'ok' : 'fail';
      if (!ok || told || devilOk === false) { if (!state.due.includes(q.id)) state.due.push(q.id); }
      else state.due = state.due.filter(x => x !== q.id);
      save();
      tell.remove();
      if (onDone) onDone(ok && !told);
    }
    function say(kind, lead, text) {
      const d = el('div', 'say ' + kind); d.innerHTML = '<b>' + lead + '</b> ' + text; talk.append(d);
    }
    return foot;
  }

  // ---- Slots --------------------------------------------------------------------------------
  function card(slot, kind, label, right) {
    slot.innerHTML = '';
    const box = el('div', 'tutor ' + kind);
    const k = el('div', 'kind'); k.innerHTML = '<span>' + label + '</span><span>' + (right || '') + '</span>';
    const inner = el('div');
    box.append(k, inner); slot.append(box);
    return { box, inner, k };
  }

  function diagnostic(slot) {
    const qs = data.questions.filter(q => q.role === 'diag');
    let i = 0;
    const step = () => {
      if (i >= qs.length || state.diagDone) {
        const c = card(slot, '', 'Where you start');
        c.inner.innerHTML = '<p class="empty">Placement done. Your skill map is in the corner (<b>Progress</b>); every section below ends with a question, and earlier ideas come back without warning.</p>';
        state.diagDone = true; save(); return;
      }
      const c = card(slot, '', 'Before you read · ' + (i + 1) + ' of ' + qs.length, 'no teaching yet, just placement');
      const foot = ask(c.inner, qs[i], 'diag', () => {
        const n = el('button', 'next'); n.textContent = i + 1 < qs.length ? 'Next question' : 'See my map';
        n.onclick = () => { i++; step(); };
        foot.lastChild.replaceWith(n);
      });
    };
    step();
  }

  function check(slot) {
    const q = Q[slot.dataset.q];
    const c = card(slot, '', 'Check your understanding', data.skills.find(s => s.id === q.skill).name);
    ask(c.inner, q, 'check');
  }

  // A review slot picks its question when it scrolls into view: one the reader got wrong first,
  // else a fresh pool question on the earlier skill with the lowest level.
  function review(slot) {
    const seen = new Set();
    const pick = () => {
      const before = sectionsBefore(slot);
      const due = state.due.map(id => Q[id]).filter(q => q && q.skill !== '*' && before.has(q.skill) && !seen.has(q.id));
      if (due.length) return due[0];
      const pool = data.questions.filter(q => q.role === 'pool' && before.has(q.skill) && !state.answered[q.id] && !seen.has(q.id));
      pool.sort((a, b) => level(a.skill) - level(b.skill));
      return pool[0];
    };
    const show = () => {
      const q = pick();
      if (!q) { slot.innerHTML = ''; return; }
      seen.add(q.id);
      const c = card(slot, 'review', 'Without looking back', data.skills.find(s => s.id === q.skill).name);
      ask(c.inner, q, 'review');
    };
    const io = new IntersectionObserver(es => { if (es.some(e => e.isIntersecting)) { io.disconnect(); show(); } }, { rootMargin: '0px 0px -20% 0px' });
    io.observe(slot);
  }

  function final(slot) {
    const start = () => {
      const qs = [];
      for (const s of data.skills) {
        const opts = data.questions.filter(q => q.role === 'pool' && q.skill === s.id);
        const fresh = opts.filter(q => !state.answered[q.id]);
        const q = (fresh.length ? fresh : opts)[0];
        if (q) qs.push(q);
      }
      data.questions.filter(q => q.skill === '*').forEach(q => qs.push(q));
      let i = 0, score = 0;
      const step = () => {
        if (i >= qs.length) return done(score, qs.length);
        const c = card(slot, 'final', 'Final assessment · ' + (i + 1) + ' of ' + qs.length, qs[i].skill === '*' ? 'everything at once' : data.skills.find(s => s.id === qs[i].skill).name);
        const foot = ask(c.inner, qs[i], 'final', ok => {
          if (ok) score++;
          const n = el('button', 'next'); n.textContent = i + 1 < qs.length ? 'Next question' : 'See the result';
          n.onclick = () => { i++; step(); };
          foot.lastChild.replaceWith(n);
        });
      };
      step();
    };
    const done = (score, total) => {
      const c = card(slot, 'final', 'Result', score + ' of ' + total);
      const weak = data.skills.filter(s => level(s.id) < TARGET);
      c.inner.innerHTML = '<pre style="margin:0 0 12px;background:none;border:0;padding:0">' + mapText() + '</pre>' +
        (weak.length ? '<p class="empty">Below the target of ' + TARGET + '/5: <b>' + weak.map(s => s.name).join(', ') +
          '</b>. Reread those sections; the review questions will come back to them.</p>' :
          '<p class="empty">Every skill is at ' + TARGET + '/5 or above.</p>');
      const again = el('button', 'next'); again.textContent = 'Take it again'; again.onclick = start;
      c.inner.append(again);
    };
    const c = card(slot, 'final', 'Final assessment', 'one question per skill, then one on everything');
    c.inner.innerHTML = '<p class="empty">No hints from the text above this time. It counts as unprompted recall, which is what moves a skill to 4/5.</p>';
    const go = el('button', 'next'); go.textContent = 'Start'; go.onclick = start; c.inner.append(go);
  }

  // Skills taught in the sections before this element.
  function sectionsBefore(node) {
    const s = new Set();
    document.querySelectorAll('[data-skill]').forEach(h => {
      if (h.compareDocumentPosition(node) & Node.DOCUMENT_POSITION_FOLLOWING) s.add(h.dataset.skill);
    });
    return s;
  }

  // ---- Skill map ----------------------------------------------------------------------------
  let focus = null;
  function mapText() {
    const w = Math.max(...data.skills.map(s => s.name.length)) + 2;
    const total = data.skills.reduce((a, s) => a + level(s.id), 0);
    const pct = Math.round(100 * total / (5 * data.skills.length));
    const bar = (n, len) => '█'.repeat(n) + '░'.repeat(len - n);
    const lines = [
      ('Topic: ' + data.topic).padEnd(w + 10) + 'overall ' + bar(Math.round(pct / 10), 10) + ' ' + pct + '%',
      '─'.repeat(w + 30)
    ];
    for (const s of data.skills) {
      const l = level(s.id);
      const tag = s.id === focus ? '  ← current focus' : (l >= TARGET ? '  ✓' : '');
      lines.push(s.name.padEnd(w) + '[' + bar(l * 2, 10) + ']  ' + l + '/5' + tag);
    }
    lines.push('─'.repeat(w + 30));
    return lines.join('\n');
  }
  const btn = el('button', 'mapbtn'); btn.innerHTML = 'Progress <b>0%</b>';
  const panel = el('div', 'mappanel');
  panel.innerHTML = '<pre></pre><div class="legend">0 unaware · 1 heard of it · 2 can follow along · 3 can do with help · 4 can do independently · 5 can teach it. Levels are earned across independent checks, at least one of them later, without the text in front of you.</div>' +
    '<div class="row2"><button data-a="save">Save state</button><button data-a="resume">Resume from…</button><button data-a="reset">Start over</button></div><textarea spellcheck="false"></textarea>';
  document.body.append(btn, panel);
  btn.onclick = () => panel.classList.toggle('open');
  const ta = panel.querySelector('textarea');
  panel.querySelector('[data-a=save]').onclick = () => { ta.style.display = 'block'; ta.value = JSON.stringify({ key: data.key, state }); ta.select(); };
  panel.querySelector('[data-a=resume]').onclick = () => {
    if (ta.style.display !== 'block') { ta.style.display = 'block'; ta.value = ''; ta.placeholder = 'Paste a saved state, then press Resume again'; return; }
    try { const s = JSON.parse(ta.value); if (s.key === data.key) { state = Object.assign(fresh(), s.state); save(); location.reload(); } } catch {}
  };
  panel.querySelector('[data-a=reset]').onclick = () => { if (confirm('Clear your progress on this page?')) { localStorage.removeItem(KEY); location.reload(); } };
  function renderMap() {
    panel.querySelector('pre').textContent = mapText();
    const total = data.skills.reduce((a, s) => a + level(s.id), 0);
    btn.innerHTML = 'Progress <b>' + Math.round(100 * total / (5 * data.skills.length)) + '%</b>';
  }
  const sectionIO = new IntersectionObserver(es => {
    for (const e of es) if (e.isIntersecting) { focus = e.target.dataset.skill; renderMap(); }
  }, { rootMargin: '0px 0px -70% 0px' });
  document.querySelectorAll('[data-skill]').forEach(h => sectionIO.observe(h));

  function el(tag, cls) { const e = document.createElement(tag); if (cls) e.className = cls; return e; }

  document.querySelectorAll('.tutor-slot').forEach(slot => {
    ({ diagnostic, check, review, final })[slot.dataset.mode](slot);
  });
  renderMap();
})();
