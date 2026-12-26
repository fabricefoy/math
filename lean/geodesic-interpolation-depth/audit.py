"""Check the ten controls, the implicit metric and the standard axiom allowlist."""
import pathlib, re, sys
out = pathlib.Path(sys.argv[1])
logs = sorted(out.glob('*.log'))
names = []
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
count = 0
for src in sorted((pathlib.Path(__file__).parent/'checks').glob('*.lean')):
    opts = [out/(src.stem + suffix) for suffix in ['.log', '-final.log']]
    path, = [p for p in opts if p.is_file()]
    data = path.read_text()
    assert not re.search(r'\b(?:sorryAx|sorry|error|warning):?\b', data), path
    found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", data)
    assert len(found) == src.read_text().count('#print axioms'), (path,len(found))
    for label, raw in found:
        assert set(re.split(r',\s*',raw)) <= allowed, (path,label,raw)
        names.append(label)
    count += 1
    print(src.stem, len(found))
assert count == 10 and len(names)==143 and names.count('Excursion.Publication.reusable_bound')==2
for required in ['witness_threshold', 'common_tolerance_growth', 'common_tolerance']:
    assert names.count('Excursion.Publication.' + required) == 1, required
explicit = (out/'ExplicitMetric.log').read_text()
assert 'lengthMetric a δ ha hδ' in explicit and 'lengthDist' in explicit
print('PASS:', count, 'logs,', len(names), 'axiom reports,', len(set(names)), 'distinct names')
print('Allowed:', ', '.join(sorted(allowed)))
