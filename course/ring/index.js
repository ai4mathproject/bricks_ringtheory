import {extensions} from './extensions.js';
import {fields} from './fields.js';
import {modules} from './modules.js';
import {ideals} from './ideals.js';
import {rings} from './rings.js';
import {intro} from './intro.js';
import {showIntro} from './graph.js';

const exam=[...rings,...ideals,...modules,...fields,...extensions];
export const allRingLevels=[...intro,...exam];
export const ringLevels=showIntro ? allRingLevels : exam;
