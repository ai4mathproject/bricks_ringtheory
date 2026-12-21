import {definitionsFor} from './concepts.js';
import {preparation} from './preparation.js';
import {productGoal} from './product-guide.js';
import {readings} from './readings.js';
import {conditions, declarations, bindingTypes} from './conditions.js';

const normalize = s => s.replace(/\s+/gu,' ').trim();
const compact = s => s.replace(/\s+/gu,'');

export function makeGuide(id,statement) {
  const definitions = definitionsFor(id);
  const texts = readings[id];
  const start = texts && Object.keys(texts)[0];
  const aliases = new Map(Object.entries(conditions[id] ?? {}).map(([type,text])=>[compact(type),text]));
  function describe(target,context='') {
    if (id==='1-1') return productGoal(target,context);
    // Lean inserts binder types and expands notation after the first block.
    // Keep the initial authored statement and the first printed goal in sync.
    const key = target===statement ? start : normalize(target);
    if (!Object.hasOwn(texts,key)) return null;
    const [text,hint] = Array.isArray(texts[key]) ? texts[key] : [texts[key]];
    return {text,hint,label:text.length>23 ? text.slice(0,22)+'…' : text};
  }

  // Match a condition to its actual Lean binding, even if the player renames it.
  function explainBinding(row) {
    const match = /^(.+?)\s+:\s+([\s\S]+)$/u.exec(row);
    const type = compact(match?.[2] ?? row);
    if (aliases.has(type)) return aliases.get(type);
    const name = match?.[1];
    if (Object.hasOwn(declarations[id] ?? {},name)) return declarations[id][name];
    if (id==='1-1') {
      const lower=/^0<([\p{L}_][\p{L}\p{N}_']*)$/u.exec(type);
      if (lower) return lower[1]+' 是正整数';
      const upper=/^([\p{L}_][\p{L}\p{N}_']*)<(\d+)$/u.exec(type);
      if (upper) return '步数 '+upper[1]+' 小于 '+upper[2];
      const pair=/^([\p{L}\p{N}_'₀-₉]+)•(\(-?\d+,\d+\))=\(0,0\)$/u.exec(type);
      if (pair) return '把 '+pair[2]+' 相加 '+pair[1]+' 次得到零';
    }
    if (id==='0-3' && type==='R') return '任取的环元素';
    if (id==='4-2' && type==='E') return '商环中的元素';
    if (Object.hasOwn(bindingTypes,type)) return bindingTypes[type];
    if (/^Add\w+$/u.test(type)) return '加法';
    if (/^Mul\w+$/u.test(type)) return '乘法';
    if (/^Sub\w+$/u.test(type)) return '减法';
    if (/^Neg\w+$/u.test(type)) return '取相反数';
    if (/^Div\w+$/u.test(type)) return '除法';
    if (/^OfNat\w+$/u.test(type)) return '数字记号';
    return '';
  }
  return {definitions,example:preparation[id],describe,explainBinding};
}
