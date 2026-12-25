"""Re-elaborate each source, check its reports and reject altered statements."""
from pathlib import Path
import os
import re
import subprocess
import sys

environment = dict(os.environ, LEAN_NUM_THREADS="1")
from collections import Counter

reports = {'Bridge': ['copy_is_fc',
            'bridge',
            'fc_of_globalFinalModel',
            'no_inacc_false',
            'theta_le_univ',
            'top_chromatic',
            'uncovered'],
 'Centered': ['centered_linked',
              'eh_of_chromatic',
              'chromatic_of_eh',
              'eh_iff_chromatic',
              'lemma5'],
 'Compact': ['compactness', 'countableStep'],
 'Final': ['sharpStep',
           'sharpSpanning',
           'sharpInterpolation',
           'decompose_of_noWeak',
           'theorem4',
           'inaccessible_of_weak',
           'FinalModel.theorem4Hyp',
           'gi_of_finalModel',
           'gi_of_globalFinalModel',
           'not_globalFinalModel_succ',
           'gi_of_display1',
           'eq_aleph_nat_of_lt_aleph_omega',
           'below_aleph_omega_succ_succ',
           'gi_upto_aleph_omega_succ'],
 'Foreman': ['foreman_centered',
             'ForemanModel.finalModel',
             'gi_of_foremanModel',
             'gi_of_foreman_global'],
 'Galvin': ['spanning_eq', 'predecessor', 'step', 'spanning', 'interpolation'],
 'ModelStep': ['ideal_linked', 'limit_arithmetic', 'of_ideals'],
 'Palette': ['earlier',
             'initial',
             'omitPoint',
             'tests',
             'linked_agreement',
             'palette_le',
             'palette_of_le',
             'palette_of_bound',
             'successorStep'],
 'Singular': ['small_cover',
              'singularDescent',
              'paletteProduct',
              'below_power',
              'one_coordinate',
              'targetSingular'],
 'Split': ['mono', 'zone_le', 'option_bound', 'byClass', 'split', 'glue']}
controls = {'Bridge': [('copy_is_fc',
             'G.chromaticCardinal = fcChromaticCardinal G',
             'G.chromaticCardinal = fcChromaticCardinal G + 1'),
            ('bridge', '(hinacc : ∀ c : Cardinal.{u}, ¬ c.IsInaccessible)', ''),
            ('no_inacc_false', 'Cardinal.{u+1}', 'Cardinal.{u}')],
 'Centered': [('centered_linked',
               '(h : CenteredIdeal κ) : LinkedIdeal κ',
               '(h : LinkedIdeal κ) : CenteredIdeal κ'),
              ('eh_of_chromatic',
               '(h : (ehGraph κ μ).chromaticCardinal ≤ κ) : EH κ μ',
               '(h : (ehGraph κ μ).chromaticCardinal ≤ Order.succ κ) : EH κ μ'),
              ('chromatic_of_eh', '(hκ : κ.IsRegular) (h : EH κ μ)', '(h : EH κ μ)'),
              ('lemma5',
               '(ehGraph (Order.succ μ) μ).chromaticCardinal ≤ Order.succ μ :=',
               '(ehGraph (Order.succ μ) μ).chromaticCardinal ≤ μ :=')],
 'Compact': [('countableStep',
              'H.chromaticCardinal = ℵ₀',
              'H.chromaticCardinal = 0')],
 'Final': [('sharpStep',
            'H.chromaticCardinal < G.chromaticCardinal',
            'H.chromaticCardinal < n'),
           ('decompose_of_noWeak',
            'c.IsSingular ∨ ∃ μ, c = Order.succ μ',
            '∃ μ, c = Order.succ μ'),
           ('theorem4',
            '(h : Theorem4Hyp Θ) : GIBelow Θ',
            '(h : Theorem4Hyp Θ) : GIBelow (Order.succ Θ)'),
           ('inaccessible_of_weak', '(hg : BelowGCH θ) (hc : c < θ)', '(hc : c < θ)'),
           ('gi_of_globalFinalModel',
            '(h : GlobalFinalModel.{u}) : GI.{u}',
            '(h : ∀ c : Cardinal.{u}, ¬ c.IsInaccessible) : GI.{u}'),
           ('not_globalFinalModel_succ', '¬ GlobalFinalModel.{u+1}', '¬ GlobalFinalModel.{u}'),
           ('gi_upto_aleph_omega_succ',
            'GIBelow (Order.succ (Order.succ (ℵ_ ω : Cardinal.{u})))',
            'GIBelow (Order.succ (Order.succ (Order.succ (ℵ_ ω : Cardinal.{u}))))'),
           ('gi_upto_aleph_omega_succ',
            '(hs : (ℵ_ ω : Cardinal.{u}).IsStrongLimit) :',
            ':')],
 'Foreman': [('foreman_centered', '(hκ : ℵ₀ < κ) (h : ForemanIdeal κ)', '(h : ForemanIdeal κ)'),
             ('gi_of_foreman_global',
              '(noInacc : ∀ c : Cardinal.{u}, ¬ c.IsInaccessible)',
              '')],
 'Galvin': [('spanning',
             'H.chromaticCardinal = n',
             'H.chromaticCardinal = Order.succ n'),
            ('interpolation',
             'n < G.chromaticCardinal',
             'G.chromaticCardinal < n')],
 'ModelStep': [('ideal_linked', '(hm : μ < κ)', '(hm : κ < μ)'),
               ('limit_arithmetic', 'c.IsStrongLimit', 'c.IsRegular'),
               ('of_ideals',
                'H.coe.chromaticCardinal = n',
                'H.coe.chromaticCardinal < n')],
 'Palette': [('earlier', '#(Set.Iio i) < κ', '#(Set.Iio i) ≥ κ'),
             ('tests', 't a i ≠ t b i', 't a i = t b i'),
             ('linked_agreement', '(h : Linked κ μ)', '(h : Linked κ κ)'),
             ('successorStep',
              'H.chromaticCardinal = κ',
              'H.chromaticCardinal = μ')],
 'Singular': [('singularDescent',
               'H.chromaticCardinal < τ',
               'H.chromaticCardinal > τ'),
              ('paletteProduct', 'Order.succ τ ≤', 'Order.succ τ >'),
              ('one_coordinate',
               'H.chromaticCardinal < τ',
               'H.chromaticCardinal > τ'),
              ('targetSingular',
               'H.chromaticCardinal = τ',
               'H.chromaticCardinal = Order.succ τ')],
 'Split': [('split',
            '(zone G (S i)).chromaticCardinal = Order.succ τ',
            '(zone G (S i)).chromaticCardinal = τ'),
           ('glue', '∀ γ < τ, ∃ i, γ <', '∀ γ < τ, ∃ i, γ >')]}

def check(text):
    return subprocess.run(
        ["lean", "-j1", "--stdin"], input=text, text=True, env=environment,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
    )


def reject(source, name, old, new):
    # Only mutate inside this theorem. The error must be in the altered proof.
    begin = re.search(rf"^theorem {re.escape(name)}(?![\w.])", source, re.M).start()
    finish = source.index("\n\n", begin)
    theorem = source[begin:finish]
    if theorem.count(old) != 1:
        sys.exit(f"Missing unique test site in {name}.")
    front = source[:begin] + theorem.replace(old, new)
    # Subsequent theorems use this statement. Omit them from the negative run.
    bad = check(front + "\n")
    start_line = source.count("\n", 0, begin) + 1
    end_line = source.count("\n", 0, finish) + 1
    lines = [int(x) for x in re.findall(r":(\d+):\d+: error", bad.stdout)]
    if (bad.returncode != 1 or not lines
            or not any(start_line <= k <= end_line for k in lines)
            or any(k < start_line for k in lines)):
        print(bad.stdout)
        sys.exit(f"The altered {name} statement was not rejected as expected.")
    print(f"Rejected altered {name}")



tree = Path(__file__).parent
checked = check((tree / "Audit.lean").read_text())
print(checked.stdout, end="")
if checked.returncode or 'warning' in checked.stdout:
    sys.exit("Axiom queries must pass without warnings.")
wanted = Counter("Galvin." + n for batch in reports.values() for n in batch)
found = Counter()
for line in checked.stdout.splitlines():
    match = re.fullmatch(r"'([A-Za-z0-9._]+)' depends on axioms: \[(.*)\]", line)
    if match:
        name, used = match.groups()
        if not set(used.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
            sys.exit("Unexpected axiom: " + line)
        found[name] += 1
    elif (match := re.fullmatch(r"'([A-Za-z0-9._]+)' does not depend on any axioms", line)):
        found[match.group(1)] += 1
    elif line.strip():
        sys.exit("Unexpected report: " + line)
if found != wanted:
    sys.exit(f"Reports do not match. Missing {wanted - found}, extra {found - wanted}.")
for module, names in reports.items():
    source = (tree / (module + ".lean")).read_text()
    if re.findall(r"^theorem ([\w.]+)", source, re.M) != names:
        sys.exit(f"Report list must match {module}.")
    if re.search(r"\b(sorry|axiom|admit|native_decide|unsafe|run_tac)\b", source):
        sys.exit("Unexpected declaration or tactic in " + module)
    ok = check(source)
    if ok.returncode or "warning" in ok.stdout:
        print(ok.stdout, end="")
        sys.exit(f"The original {module} must succeed without warnings.")
    for args in controls[module]:
        reject(source, *args)
print(f"Verified {sum(found.values())} axiom reports and rejected {sum(map(len, controls.values()))} alterations.")
