import {extensions} from './extensions.js';
import {fields} from './fields.js';
import {modules} from './modules.js';
import {ideals} from './ideals.js';
import {rings} from './rings.js';
import {intro} from './intro.js';
export const ringLevels = [...intro,...rings,...ideals,...modules,...fields,...extensions];
