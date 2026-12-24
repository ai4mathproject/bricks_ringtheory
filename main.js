import {upgradePracticeProgress,previousProofs} from './course/ring/practice-progress.js';
import {recoverSimpSteps} from './course/ring/tactics.js';
import {levels,visibleURL,upgradeIntroProgress} from './course/levels.js';
import { check, dispose } from './runtime/lean.mjs';
import { prepareRuntime } from './runtime/preparation.mjs';
import { makeProofChecker } from './proof.js';
import { makeTermProbe } from './ui/term-probe.js';
import { editHints, loadHintOverrides } from './author.js';
import { mountGame } from './ui/game.js';
import { configureUI, normalizeLanguage, preferredLanguage } from './i18n/ui.js';
import { appliesCourseHint, localizeLevel } from './i18n/courses/index.js';

const entry=visibleURL(location.href);
if(entry!==location.href) history.replaceState(history.state,'',entry);
let storage;
try { storage = globalThis.localStorage; } catch { /* Language can still be selected by URL. */ }
const language = preferredLanguage(location.search, storage, navigator.languages);
configureUI(language);
const siteId = document.querySelector('meta[name="lean4bricks-game"]')?.content;
const stateKey = 'lean4bricks.' + siteId + '.v1';
let saved=history.state?.brickLanguageDrafts;
if(!saved) {
  try { saved=JSON.parse(storage?.getItem(stateKey) || '{}'); } catch { /* Fresh session. */ }
}
const upgraded=upgradePracticeProgress(upgradeIntroProgress(recoverSimpSteps(saved,levels)));
if(upgraded!==saved) {
  // Use the same in-memory handoff as a language change. The normal save
  // path clears it once the game has successfully stored the restored draft.
  history.replaceState({...history.state,brickLanguageDrafts:upgraded},'');
}
const initialLevel=new URLSearchParams(location.search).get('level') || upgraded?.current;
const runtime = prepareRuntime(check, dispose);
runtime.warm(levels.find(level => level.id === initialLevel) || levels[0]);
const app = document.getElementById('app');
const playableLevels = levels.map(original => {
  const level = localizeLevel(original, null, language);
  const courseLocale = level.courseLocale || original.authoredCourse?.language || 'zh';
  return {...level, archivedProofs:previousProofs(upgraded,level.id), courseLocale, gameTitle:level.courseTitle || original.gameTitle, requestedCourseLocale:language,
    courseFallback:normalizeLanguage(courseLocale) !== language,
    defaultHints:level.hints, hints:loadHintOverrides(level.id,language) ?? level.hints};
});

let cursorService;
async function checkCursor(...args) {
  cursorService ??= import('./ui/cursor-goal.js').then(module => module.makeCursorGoalChecker(runtime.check));
  return (await cursorService)(...args);
}

let matchService;
async function checkRewriteMatches(...args) {
  matchService ??= import('./ui/rewrite-matches.js').then(module => module.makeRewriteMatchChecker(runtime.check))
    .catch(error => { matchService = undefined; throw error; });
  return (await matchService)(...args);
}

let applications, ruleFilter;
async function checkApplicationMatches(...args) {
  applications ??= import('./ui/application-matches.js').then(m => m.makeApplicationMatchChecker(runtime.check))
    .catch(error => { applications = undefined; throw error; });
  return (await applications)(...args);
}
async function checkApplicableRules(...args) {
  ruleFilter ??= import('./ui/applicable-rules.js').then(m => m.makeApplicableRulesChecker(runtime.check))
    .catch(error => { ruleFilter = undefined; throw error; });
  return (await ruleFilter)(...args);
}

mountGame(app, {
  levels: playableLevels,
  siteId,
  checkProof: makeProofChecker(runtime.check),
  checkTerm: makeTermProbe(runtime.check),
  checkCursor,
  checkRewriteMatches,
  checkApplicationMatches,
  checkApplicableRules,
  cancelCheck: runtime.cancel,
  runtimePreparation: runtime,
  editHints,
  appliesCourseHint,
});
