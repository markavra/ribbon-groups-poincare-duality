# Проверка приоритета · 22 декабря 2026 года

**Итог.** В просмотренных источниках я не нашёл более раннего доказательства второго ненумерованного предположения со страницы 2137 во всей общности. Доказательств первенства или того, что задача однозначно сохраняла статус открытой до этого черновика, тоже нет. Публикаций по результатам проекта не делалось.

## С чем сравнивали

Для любой нулевой хирургии M на узле, любой ленточной группы G и любого эпиморфизма π₁M → G утверждается исчезновение Hom над ℤ[G] из Hᵢ соответствующего G-накрытия в ℤ[G] при i = 1 и 2. Проверялось совпадение кванторов, коэффициентов и обеих степеней. Асферичность обычного ленточного диска, классификация для одной группы, исчезновение только Ext¹ или специальный случай PTFA не равносильны этому утверждению.

| Первоисточник | Что удалось установить |
|---|---|
| [Фридль и Тайхнер, с. 2137](https://math.berkeley.edu/~teichner/Papers/topslice.pdf#page=9) | Оба значения i записаны в виде предположения. Гипотеза 1.8 на с. 2134 включает также L-теоретическое условие. [Авторская поправка](https://arxiv.org/pdf/math/0505233#page=31) касается примера к теореме 1.3. |
| [Ашенбреннер, Фридль и Вильтон, § 9.15](https://arxiv.org/pdf/1205.0202#page=107) | Вопрос 9.31 об асферичности комплекса представления. Авторы явно объясняют связь с Уайтхедом. Это отдельное утверждение. |
| [Конвей и Пауэлл, лемма 2.1](https://arxiv.org/pdf/1902.05321#page=6) | В формулировке две конкретные группы. |
| [Конвей, замечания 1.5 и 1.11](https://arxiv.org/pdf/2201.04465#page=3) | Обсуждаются условие Ext в случае PTFA и асферичность при фиксированной группе. Это не доказательство общей формулы Hom и не утверждение о её открытости в декабре 2026 г. |
| [Ча и Пауэлл, стр. 24–25](https://arxiv.org/pdf/1411.1621#page=24) | Обсуждаются хирургия и условия для конкретных примеров. |
| [Хиллман, теорема 4](https://arxiv.org/pdf/1502.04385#page=7) | Снимает претензию на самостоятельность вывода о дисках с уже известной двумерной моделью и χ = 0. К произвольному эпиморфизму из группы нулевой хирургии этот критерий напрямую не применяется. |
| [Бартольди, Ионин, Кузминский и Михайлов, следствие B](https://arxiv.org/pdf/2612.22493#page=1) | Даёт локальную индикабельность для приложения к ленточным группам. Само обнуление двух Hom в этой формулировке не заявлено. |
| [Садофски Коста](https://arxiv.org/abs/2612.25001) | Работа ссылается на результат об Уайтхеде для задачи о неподвижной точке. |
| [Ионин и соавторы, § о ленточных зацеплениях](https://arxiv.org/pdf/2612.34007#page=23) | Изучаются конкретные зацепления, инварианты и пополнения. Другие кванторы и цель. |

## Почему здесь возможен самостоятельный вклад

Для первой степени можно отказаться от пятичленной последовательности и использовать дерево, задающее ленточную группу. Прямой аргумент через центральные расширения проверен в Lean. На второй степени сведение к коциклам и вычисление с инволюцией тоже проверены, но при явном условии о концах группы. Не установлено, что этот подход никто не использовал ранее. Ещё один возможный вклад — устранение отдельного предположения о двойственном модуле второй гомологии в аргументе двойственности. Это следует оценивать отдельно от решения поставленной в 2005 году задачи.

## Объём поиска и ограничения

Выгрузки OpenAlex для трёх исходных работ дали 32, 9 и 1 запись. Для первой карточка показывала 33 ссылки, но запрос списка вернул 32 записи. В Semantic Scholar для тех же работ найдено 35, 8 и 0 записей. Результаты перекрываются и содержат дубликаты. Ни одна сумма этих чисел не является количеством независимых проверенных статей. Дата сверки — 22.12.2026.

Проверены названия, доступные метаданные и совпадения в текстах. В 33 PDF на arXiv, включая исходные работы и контрольные статьи, выполнен машинный поиск фрагментов о ленточных группах, локальной индикабельности, условиях Ext, парах Пуанкаре, Уайтхеде и ссылках FT05/Con24. Релевантные места дополнительно сверены по первоисточникам. Полностью построчное чтение всех работ не проводилось. Поиск по PDF может пропускать формулы и переносы. Для новых статей индексация запаздывает, особенно за восемь дней с появления препринта. Работа с другой терминологией или без ссылки на оригинал могла ускользнуть. Независимой экспертизы специалистов нет.

## Фридль и Тайхнер · [OpenAlex](https://api.openalex.org/works?filter=cites:W2148764193&per_page=200)

- 2015 [3-Manifold Groups](https://doi.org/10.4171/154)
- 2010 [A Survey of Twisted Alexander Polynomials](https://doi.org/10.1007/978-3-642-15637-3_3)
- 2025 [4-manifolds with boundary and fundamental group \mathbb{Z}](https://doi.org/10.4171/cmh/587)
- 2009 [Knot concordance and higher-order Blanchfield duality](https://doi.org/10.2140/gt.2009.13.1419)
- 2025 [The 4-dimensional disc embedding theorem and dual spheres](https://doi.org/10.1007/s00029-025-01069-y)
- 2009 [Metabelian representations, twisted Alexander polynomials, knot slicing, and mutation](https://doi.org/10.1007/s00209-009-0548-1)
- 2012 [Topologically slice knots with nontrivial Alexander polynomial](https://doi.org/10.1016/j.aim.2012.05.019)
- 2026 [Constructing Locally Flat Surfaces in 4-Manifolds](https://doi.org/10.1007/978-3-032-13494-3_5)
- 2026 [Homeomorphisms of surfaces in 4-manifolds](https://doi.org/10.48550/arxiv.2609.01545)
- 2009 [New constructions of slice links](https://doi.org/10.4171/cmh/175)
- 2009 [TOPOLOGICAL 4-MANIFOLDS WITH GEOMETRICALLY TWO-DIMENSIONAL FUNDAMENTAL GROUPS](https://doi.org/10.1142/s1793525309000084)
- 2021 [Characterisation of homotopy ribbon discs](https://doi.org/10.1016/j.aim.2021.107960)
- 2008 [Link concordance and generalized doubling operators](https://doi.org/10.2140/agt.2008.8.1593)
- 2007 [Higher-order Alexander invariants and filtrations of the knot concordance group](https://doi.org/10.1090/s0002-9947-07-04177-3)
- 2024 [Homotopy ribbon discs with a fixed group](https://doi.org/10.2140/agt.2024.24.4575)
- 2018 [An Explicit Computation of the Blanchfield Pairing for Arbitrary Links](https://doi.org/10.4153/cjm-2017-051-5)
- 2021 [The bipolar filtration of topologically slice knots](https://doi.org/10.1016/j.aim.2021.107868)
- 2025 [Aspherical 4-manifolds with elementary amenable fundamental group](https://doi.org/10.48550/arxiv.2501.12512)
- 2020 [A FAST ALGORITHM FOR CALCULATING S-INVARIANTS](https://doi.org/10.1017/s0017089520000257)
- 2015 [Casson towers and slice links](https://doi.org/10.1007/s00222-015-0639-z)
- 2017 [Knot concordances and alternating knots](https://doi.org/10.1307/mmj/1491465685)
- 2014 [Nonconcordant links with homology cobordant zero-framed surgery manifolds](https://doi.org/10.2140/pjm.2014.272.1)
- 2007 [Knot concordance and Blanchfield duality](https://doi.org/10.48550/arxiv.0705.3987)
- 2014 [Slice ribbon conjecture, pretzel knots and mutation](https://openalex.org/W2281263694)
- 2025 [Action of the Mazur pattern up to topological concordance](https://doi.org/10.2140/agt.2025.25.2115)
- 2010 [Knotted holomorphic discs in](https://doi.org/10.1515/crelle.2010.079)
- 2020 [Topological spines of 4–manifolds](https://doi.org/10.2140/agt.2020.20.3589)
- 2006 [Correction to ‘New topologically slice knots’](https://doi.org/10.2140/gt.2006.10.2501)
- 2020 [Amenable signatures, algebraic solutions and filtrations of the knot concordance group](https://doi.org/10.2140/agt.2020.20.2413)
- 2023 [A criterion for double sliceness](https://doi.org/10.48550/arxiv.2310.07610)
- 2026 [On classifying knotted surfaces](https://doi.org/10.48550/arxiv.2611.16124)
- 2026 [INVISIBLE EXACT LAGRANGIAN CONCORDANCES AND CENTRALIZER RIGIDITY](https://doi.org/10.5281/zenodo.24645433)

## Конвей · [OpenAlex](https://api.openalex.org/works?filter=cites:W4405637114&per_page=200)

- 2025 [4-manifolds with boundary and fundamental group \mathbb{Z}](https://doi.org/10.4171/cmh/587)
- 2026 [Constructing Locally Flat Surfaces in 4-Manifolds](https://doi.org/10.1007/978-3-032-13494-3_5)
- 2026 [Homeomorphisms of surfaces in 4-manifolds](https://doi.org/10.48550/arxiv.2609.01545)
- 2024 [Immersed surfaces with knot group \mathbb{Z}](https://doi.org/10.48550/arxiv.2410.04635)
- 2025 [Action of the Mazur pattern up to topological concordance](https://doi.org/10.2140/agt.2025.25.2115)
- 2025 [Slice disks modulo local knotting](https://doi.org/10.48550/arxiv.2503.09870)
- 2024 [Slice knots and knot concordance](https://doi.org/10.5802/wbln.39)
- 2023 [A criterion for double sliceness](https://doi.org/10.48550/arxiv.2310.07610)
- 2026 [On classifying knotted surfaces](https://doi.org/10.48550/arxiv.2611.16124)

## Уайтхед · [OpenAlex](https://api.openalex.org/works?filter=cites:W7252400102&per_page=200)

- 2026 [The Casacuberta-Dicks conjecture](https://doi.org/10.48550/arxiv.2612.25001)

## Поисковые запросы для перепроверки

Помимо перехода по ссылкам цитирования использованы, в частности, такие запросы

- `"ribbon groups" "Friedl" "Teichner" Hom vanishing conjecture 2137 asphericity Ext locally indicable`
- `"FT05, Lemma 3.3" ribbon group knot "Ext" vanishing "PTFA"`
- `"ribbon group conjecture" ribbon disc Whitehead December 2026`
- `"2612.22493" "ribbon" applications Friedl ribbon knots discs disk groups after:2026-12-14`
- `"ribbon" "conjecture 1.8" "Friedl" Teichner groups known L4`

Репозиторий [Whitehead в Lean](https://github.com/madoka-wizard/whitehead-conjecture) содержит доказательство следствия B для подкомплексов. Это не готовая формализация нулевой хирургии, ленточных групп или целевого обнуления. Отдельный инструмент полнотекстового поиска по научным статьям оказался недоступен. Использованы веб-поиск, OpenAlex, Semantic Scholar и собственный поиск по 33 PDF.

## Вторая база · Semantic Scholar

Для воспроизведения даны ссылки на карточки и численность списков. Записи этой базы нередко дублируют друг друга.

- [New topologically slice knots](https://www.semanticscholar.org/paper/533d07fbdc04eecc228d449a038504574408a1b0) — 35
- [Homotopy ribbon discs with a fixed group](https://www.semanticscholar.org/paper/3521152894cc9f594c7729cb5a9b1fd5ff1fdb31) — 8
- [On the Whitehead asphericity conjecture](https://www.semanticscholar.org/paper/3083e0fb07ac596c1d550416c2dd582a16d168ec) — 0

## PDF, проверенные по тексту

Числа в правом столбце обозначают совпадения поисковых выражений. Они не измеряют ни близость результата, ни количество новых теорем. Среди 33 работ есть и исходная статья 2005 года.

| arXiv | Страниц | Совпадений |
|---|---:|---:|
| [0705.3987](https://arxiv.org/abs/0705.3987) | 54 | 1 |
| [0709.2148](https://arxiv.org/abs/0709.2148) | 19 | 2 |
| [0710.3082](https://arxiv.org/abs/0710.3082) | 58 | 1 |
| [0801.3677](https://arxiv.org/abs/0801.3677) | 45 | 1 |
| [0802.0995](https://arxiv.org/abs/0802.0995) | 27 | 1 |
| [0804.1355](https://arxiv.org/abs/0804.1355) | 24 | 1 |
| [0808.0791](https://arxiv.org/abs/0808.0791) | 6 | 1 |
| [0905.0591](https://arxiv.org/abs/0905.0591) | 42 | 6 |
| [1001.1538](https://arxiv.org/abs/1001.1538) | 27 | 3 |
| [1309.5051](https://arxiv.org/abs/1309.5051) | 26 | 5 |
| [1411.1621](https://arxiv.org/abs/1411.1621) | 34 | 22 |
| [1502.04385](https://arxiv.org/abs/1502.04385) | 17 | 0 |
| [1512.08414](https://arxiv.org/abs/1512.08414) | 10 | 1 |
| [1606.06807](https://arxiv.org/abs/1606.06807) | 27 | 3 |
| [1706.00226](https://arxiv.org/abs/1706.00226) | 23 | 0 |
| [1710.07803](https://arxiv.org/abs/1710.07803) | 27 | 4 |
| [1902.05321](https://arxiv.org/abs/1902.05321) | 24 | 31 |
| [1905.03608](https://arxiv.org/abs/1905.03608) | 18 | 1 |
| [2006.05209](https://arxiv.org/abs/2006.05209) | 18 | 3 |
| [2201.04465](https://arxiv.org/abs/2201.04465) | 9 | 46 |
| [2212.13640](https://arxiv.org/abs/2212.13640) | 37 | 7 |
| [2310.07610](https://arxiv.org/abs/2310.07610) | 14 | 27 |
| [2410.04635](https://arxiv.org/abs/2410.04635) | 76 | 0 |
| [2412.18423](https://arxiv.org/abs/2412.18423) | 34 | 6 |
| [2501.12512](https://arxiv.org/abs/2501.12512) | 30 | 3 |
| [2503.09870](https://arxiv.org/abs/2503.09870) | 22 | 4 |
| [2609.01545](https://arxiv.org/abs/2609.01545) | 62 | 5 |
| [2611.16124](https://arxiv.org/abs/2611.16124) | 17 | 7 |
| [2612.22493](https://arxiv.org/abs/2612.22493) | 10 | 14 |
| [2612.25001](https://arxiv.org/abs/2612.25001) | 3 | 5 |
| [math/0411641](https://arxiv.org/abs/math/0411641) | 33 | 4 |
| [math/0505233](https://arxiv.org/abs/math/0505233) | 34 | 65 |
| [math/0505594](https://arxiv.org/abs/math/0505594) | 28 | 0 |
