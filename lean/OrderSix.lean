import SupportTours

/-!
# Order six de Bruijn cycles and minimum string attractors

Lean 4.24.0. All positions, including the cut, are zero based.
The main theorem is `OrderSix.orderSix` at the end of the file.
The word `tour q` is independent of the cut.
-/

namespace OrderSix

open SupportTours

/-! ## Literal walks and edge certificates -/

section

set_option maxRecDepth 10000

set_option maxHeartbeats 4000000

def B2 : Block := ⟨11011101100110001000111001011010000101010010011110101111100000, 62, 6⟩

theorem B2close : Closed B2.root B2.body := Block.closed (by decide) (by decide +kernel)

theorem B2full : complete 2 6 (B2.edgeBits 2 6) := by unfold complete; decide +kernel

def B3 : Block := ⟨10000212002212010222210111200111220101121021221012011002221102021001122102010002010120010021121001210002211001222001220212220210210020012020112120000122100102110021020201021202021201110220011201120021211000211120211110201101202101212022012121022111021122022100012122002110222010202211201010221021110121012201201210200010201222100212202012111002011112012022121002201112101020011020021010122220112200101211021212012211012212021210112220122000120020120001121101021011022122011021022010012010022101002021101120200102202112022210222120012112000210000, 540, 6⟩

theorem B3close : Closed B3.root B3.body := Block.closed (by decide) (by decide +kernel)

theorem B3full : complete 3 6 (B3.edgeBits 3 10) := by unfold complete; decide +kernel

def B4 : Block := ⟨21000321200313201203001203101223102312300312010312023313020113120223101123202113302213201013222013002310002313002013322013312013112013032012311012332012230122230131200321320001321100320102302131021032131012032123032121033021131023031321011321031233001231203130212030213320213120331320221302331203201123022103132300102310332011302321202310221330231012301332301112301202321023301321021302101312302103332103203122203121103322101323301022331020331120230132310211300221310022312021300121310323130123130231130213012213031230301233021322001302111302031020031210032111032122033123010213110223010023213011233031220231330201301211303211302221300321022321030021331023231001233101213013202311023331021230001230011231020231220131320031022231031223001223201302301132302123100322110302102313203131201133201310201312200311230331200131210130200133200132230112030312000312210323010320212320011320132210230121230201033231010233210203132202133002103112203133203103222103321010322012321001323031213032212032210033212013332010323210133210030212130002132100230101231013213030211230021233011213020213202103022113012033012103221301020301023211032231002130332110230013203310220310020312320121330123230123031023311020321300211320201323201003231030201233301223301200331210310213330212230211031212033312020311120323120023120123023121023201113200213130220132120311021323013022123011023221030321330321033122030112230311203120301322031132030122032101232031121030120132001232201132201030231310223110320133021003123103211203321302231303231100233100231110231120030121320321101320110323310320010321000, 1560, 6⟩

theorem B4close : Closed B4.root B4.body := Block.closed (by decide) (by decide +kernel)

theorem B4full : complete 4 6 (B4.edgeBits 4 11) := by unfold complete; decide +kernel

def B5 : Block := ⟨32100432120431320414320014322014324011324021314020314023014223014023140324102343102433102403142302144302142304132304112304121304213104213304210304211304221304421303421403321403124403123403121403421031420031421032431032421034231004231034201034221034421033421003421203431202431302431200431230401231400231410230410231440231140233140223140243110243140213410213400213430213420123401223401324012324013424013234010234130241130244130214130224130423130424130324120324130124034121034120314320412340213040213240313240413210430212430012432011432021431021434021134021432010432014342014302410342130142340142310142330142430112430412230414230014232014132004132024131024231024132014432012433012443012143023142030142034112034412030412033412013442013242013342011342041332041132040132140132043112043211043231044231042431002431023421023441023341022341012344012304412302414302014312044312034012134012431012434012334012034123042143012043012342013432013423013420311420331420431020431420130420131420231430210431240031240130240131240310244310224310423014123004123034124033124043120143320142301242301142303142403122403112403012413002413402013412003412203413204213024213041233041243031241030241302041322041312041342001342201340221340321140322140302143032143042123043122043121043421013421043221043321042331042031243021143022143002143302140320140321240321340421340241330241230143210403210443210143203142203144203141203421103424103124203134202134402133402123404123204103234104231401234100234102034142032141032041302341402341204331204031204231204341202341102340112340012343012243010243210340210343210243410243013244013224013324010324014323014423010423410324410321400321440321420310422310412310402312402313402310432410322410332410132410032411032414032314042311042321041324001324301243014213004213204413203410232410432140232140432130432100, 1800, 6⟩

theorem B5close : Closed B5.root B5.body := Block.closed (by decide) (by decide +kernel)

theorem B5full : complete 5 6 (B5.edgeBits 5 11) := by unfold complete; decide +kernel

end

/-! ## Witness steps and first visits -/

section

set_option maxRecDepth 10000

set_option maxHeartbeats 4000000

def witnesses3_4 : List (Nat × Nat) := [
  (2,413),(14,95),(57,462),(43,88),(3,414),(117,444),(21,522),(165,378),
  (59,494),(39,348),(122,311),(74,107),(35,146),(51,174),(199,208),(58,133),
  (64,73),(179,350),(28,385),(4,337),(69,84),(45,120),(11,206),(53,188),
  (48,183),(85,172),(70,79),(67,250),(25,190),(103,394),(126,495),(132,207),
  (40,91),(119,344),(19,358),(108,393)]

theorem ok3_4 : complete 3 4 (B3.pairBits 3 4 0 witnesses3_4) := by
  unfold complete; decide +kernel

def witnesses3_5 : List (Nat × Nat) := [
  (1,442),(94,397),(56,467),(340,383),(2,413),(184,443),(216,285),(164,228),
  (95,458),(7,347),(14,535),(106,277),(34,145),(50,173),(374,462),(57,528),
  (63,508),(71,322),(203,296),(273,384),(140,341),(128,437),(161,380),(68,83),
  (417,479),(231,444),(175,449),(185,302),(52,251),(391,472),(21,522),(47,200),
  (171,223),(165,325),(378,470),(37,405),(59,102),(319,459),(191,235),(39,348),
  (333,517),(8,259),(364,536),(134,311),(15,122),(31,65),(238,426),(148,290),
  (74,211),(111,420),(104,226),(389,447),(35,169),(13,515),(355,429),(461,507),
  (42,87),(82,315),(116,174),(51,521),(98,199),(222,469),(208,404),(58,493),
  (258,351),(133,363),(64,307),(73,237),(110,268),(168,514),(115,520),(323,403),
  (350,492),(151,179),(178,361),(247,329),(274,336),(248,293),(28,44),(10,205),
  (261,438),(4,337),(214,381),(162,345),(84,386),(69,138),(249,415),(45,366),
  (317,331),(29,418),(11,445),(142,313),(206,305),(90,401),(118,343),(439,532),
  (77,252),(188,287),(124,392),(22,486),(338,441),(55,454),(201,382),(183,215),
  (100,534),(33,224),(85,172),(266,527),(70,79),(326,359),(139,483),(67,416),
  (301,502),(20,250),(377,481),(190,318),(25,38),(121,310),(289,425),(103,394),
  (60,434),(12,428),(157,460),(126,244),(240,495),(97,207),(132,233),(236,306),
  (91,353),(40,505),(150,349),(177,512),(292,451),(213,344),(137,500),(119,423),
  (280,312),(76,187),(54,182),(253,526),(271,358),(19,66),(24,189),(393,427),
  (125,156),(108,220),(113,474),(212,499),(18,525),(219,432)]

theorem ok3_5 : complete 3 5 (B3.pairBits 3 5 0 witnesses3_5) := by
  unfold complete; decide +kernel

def witnesses4_4 : List (Nat × Nat) := [
  (2,599),(82,805),(171,270),(21,30),(70,931),(215,266),(20,95),(214,223),
  (90,1341),(3,372),(141,162),(42,855),(104,317),(69,936),(34,133),(85,172),
  (4,97),(22,595),(136,193),(75,174),(94,685),(227,914),(43,658),(124,145)]

theorem ok4_4 : complete 4 4 (B4.pairBits 4 4 0 witnesses4_4) := by
  unfold complete; decide +kernel

def witnesses4_5 : List (Nat × Nat) := [
  (1,598),(439,904),(275,715),(127,249),(369,930),(506,1524),(353,561),(526,702),
  (25,1384),(884,1421),(793,1168),(321,744),(576,681),(2,148),(532,1184),(599,920),
  (549,654),(622,1537),(1361,1370),(1217,1227),(82,805),(440,1495),(347,662),(12,52),
  (858,1017),(492,1022),(132,328),(39,175),(569,1231),(171,716),(1287,1500),(1091,1309),
  (290,1439),(188,852),(115,646),(9,96),(21,421),(158,250),(30,487),(846,1281),
  (402,693),(625,1293),(135,204),(720,1299),(820,949),(476,937),(1087,1180),(494,587),
  (460,931),(70,515),(64,1068),(426,1334),(867,1213),(507,756),(215,1352),(1047,1171),
  (180,830),(224,593),(198,1221),(500,965),(7,731),(424,865),(610,1327),(520,661),
  (342,669),(1438,1519),(114,604),(1266,1426),(20,1476),(255,354),(562,774),(168,453),
  (892,1057),(527,816),(214,991),(725,979),(223,389),(330,499),(254,1265),(213,815),
  (303,510),(78,939),(140,161),(41,1064),(504,915),(316,876),(485,697),(511,544),
  (1060,1303),(304,809),(90,1341),(33,467),(298,589),(218,479),(462,800),(927,1007),
  (1001,1364),(27,372),(195,1349),(1185,1386),(448,973),(431,571),(843,1014),(635,1256),
  (286,650),(173,1538),(162,412),(141,623),(384,591),(766,1436),(245,986),(48,272),
  (42,790),(855,886),(108,1065),(522,1311),(101,1496),(60,278),(418,1122),(379,1510),
  (409,1096),(368,1103),(451,1132),(229,376),(925,1192),(382,841),(1336,1369),(1109,1226),
  (877,910),(289,1090),(362,486),(481,795),(220,740),(936,1023),(69,493),(242,1067),
  (265,671),(953,1220),(827,1084),(896,1535),(1413,1547),(34,133),(474,1072),(388,1199),
  (394,468),(497,968),(139,633),(309,1302),(1000,1556),(85,711),(299,1515),(172,405),
  (590,1049),(746,765),(262,271),(323,752),(103,840),(68,935),(153,1055),(832,961),
  (443,463),(683,728),(802,1381),(4,559),(16,97),(464,706),(10,80),(579,1356),
  (62,941),(595,729),(22,518),(129,684),(166,890),(117,688),(226,488),(648,1330),
  (209,908),(123,144),(613,1144),(551,734),(547,574),(326,1397),(112,667),(301,797),
  (483,636),(136,1345),(205,615),(193,1161),(346,835),(374,455),(472,1357),(75,174),
  (295,580),(1269,1308),(151,630),(29,157),(514,1051),(755,1046),(730,1031),(553,742),
  (359,950),(130,567),(238,1443),(94,685),(222,1114),(118,1238),(365,1106),(436,535),
  (227,315),(489,1290),(1059,1296),(32,894),(1100,1223),(200,371),(628,649),(107,956),
  (49,975),(1247,1376),(43,210),(258,1191),(381,1529),(1196,1229),(818,1235),(124,901),
  (145,1214),(340,602),(387,1042),(862,967),(695,807),(84,404),(102,981),(333,1411),
  (15,558),(357,594),(192,614),(294,471),(93,566),(314,1295),(380,881),(339,900)]

theorem ok4_5 : complete 4 5 (B4.pairBits 4 5 0 witnesses4_5) := by
  unfold complete; decide +kernel

def witnesses5_5 : List (Nat × Nat) := [
  (1,237),(545,992),(1010,1571),(923,998),(24,1729),(183,343),(750,938),(286,686),
  (34,673),(1323,1782),(831,1602),(617,1058),(47,662),(637,701),(767,902),(727,1696),
  (506,575),(53,518),(12,172),(83,355),(136,798),(65,1418),(471,600),(270,1317),
  (877,1240),(883,1234),(190,871),(52,1196),(202,1411),(275,1214),(823,1288),(244,1315),
  (162,597),(2,1024),(572,899),(414,1223),(398,522),(713,1712),(127,1485),(294,357),
  (560,1031),(999,1524),(1321,1786),(1183,1682),(462,639),(91,1346),(31,676),(282,344),
  (850,997),(29,230),(321,636),(951,1230),(1457,1750),(470,605),(261,888),(909,1427),
  (718,1615),(818,1517),(1089,1188),(763,904),(118,175),(487,592),(218,1403),(1161,1692),
  (21,1242),(199,437),(154,781),(838,1652),(50,1745),(432,723),(1224,1562),(547,868),
  (1552,1661),(113,1226),(1328,1349),(334,1105),(494,587),(482,797),(835,882),(213,1404),
  (1308,1455),(42,669),(323,620),(467,638),(28,984),(16,314),(914,965),(146,1319),
  (74,186),(740,1205),(820,1291),(891,1026),(947,1232),(501,582),(228,1461),(919,1132),
  (70,446),(125,1009),(622,943),(39,672),(661,1312),(568,901),(1140,1239),(195,1740),
  (496,583),(161,331),(421,1326),(827,1490),(793,1715),(805,1384),(55,736),(520,811),
  (92,180),(60,1419),(1332,1557),(416,906),(607,689),(390,1436),(277,1726),(265,886)]

theorem ok5_5 : complete 5 5 (B5.pairBits 5 5 0 witnesses5_5) := by
  unfold complete; decide +kernel

def hooks : List Nat := [
  1,2,5,12,16,21,24,28,29,31,34,39,42,47,
  50,52,53,54,55,56,60,65,67,70,74,79,83,87,
  91,92,113,118,125,127,129,136,146,154,157,158,161,162,
  183,190,195,199,202,213,218,228,241,244,265,270,275,277,
  282,286,290,291,299,321,323,324,352,385,390,394,402,409,
  414,416,417,421,432,436,459,462,467,471,482,490,494,496,
  501,506,511,516,537,545,547,559,560,568,572,607,637,653,
  666,681,713,727,740,747,750,783,788,793,827,831,835,838,
  877,883,909,999,1010,1183,1457,1552]

end

/-! ## Expanded walks on three or more letters -/

section

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
variable {v t w u bdy : W} {i j k p q : Nat}

/- The original first visits used to attach the wheels. The second check
   covers every full-support rotation, not just the chosen representatives. -/
theorem hook_bounds : ∀ i ∈ hooks, i < B5.len := by
  exact fun _ hi => of_decide_eq_true (List.all_eq_true.mp
    (show hooks.all (fun i => decide (i < B5.len)) = true by decide +kernel) _ hi)

theorem rotations : complete 6 6 (B5.ringBits 5 hooks) := by
  unfold complete; decide +kernel

def V2 (a : Nat) : W := [a,a,a,a,a]

def V3 (a b : Nat) : W := [a,a,a,a,b]

def V4 (a b c : Nat) : W := [a,a,a,b,c]

def V5 (a b c d : Nat) : W := [a,a,b,c,d]

def W2 (a b : Nat) := B2.body.map (label [a,b])
theorem closed2 (a b : Nat) : Closed (V2 a) (W2 a b) :=
  B2close.map (label [a,b])

theorem len2 (a b : Nat) : (W2 a b).length = 62 := by
  rw [W2,List.length_map,Block.body_len]; rfl

theorem edges2 (a b : Nat) (hu : Uses 2 u) (elen : u.length = 6) :
    Found (V2 a) (W2 a b) (u.map (label [a,b])) :=
  (Block.edges (B:=B2) B2full hu elen).map (label [a,b])

theorem slot2 (a b : Nat) : Visit (V2 a) (W2 a b) 1 (V3 a b) :=
  (Block.visit (B:=B2) (by decide : 1 < B2.len) (by decide : 5 ≤ B2.order)).map
    (label [a,b])

def W3 (a b c : Nat) := B3.body.map (label [a,b,c])
theorem closed3 (a b c : Nat) : Closed (V3 a b) (W3 a b c) :=
  B3close.map (label [a,b,c])

theorem len3 (a b c : Nat) : (W3 a b c).length = 540 := by
  rw [W3,List.length_map,Block.body_len]; rfl

theorem edges3 (a b c : Nat) (hu : Uses 3 u) (elen : u.length = 6) :
    Found (V3 a b) (W3 a b c) (u.map (label [a,b,c])) :=
  (Block.edges (B:=B3) B3full hu elen).map (label [a,b,c])

theorem slot3 (a b c : Nat) : Visit (V3 a b) (W3 a b c) 1 (V4 a b c) :=
  (Block.visit (B:=B3) (by decide : 1 < B3.len) (by decide : 5 ≤ B3.order)).map
    (label [a,b,c])

theorem raw3 (a b c : Nat) : Supports 6 (V3 a b) (W3 a b c) [a,b,c] := by
  intro u hu _
  change Uses 3 u at hu
  unfold Target
  rw [List.length_map]
  refine ⟨edges3 a b c hu, ?_⟩
  intro hk
  unfold Hard at hk
  have := hu.le
  have eq : u.length = 4 ∨ u.length = 5 := by omega
  rcases eq with eq|eq
  · exact (Block.pairs (B:=B3) ok3_4 (by decide) hu eq).map (label [a,b,c])
  · exact (Block.pairs (B:=B3) ok3_5 (by decide) hu eq).map (label [a,b,c])

def W4 (a b c d : Nat) := B4.body.map (label [a,b,c,d])
theorem closed4 (a b c d : Nat) : Closed (V4 a b c) (W4 a b c d) :=
  B4close.map (label [a,b,c,d])

theorem len4 (a b c d : Nat) : (W4 a b c d).length = 1560 := by
  rw [W4,List.length_map,Block.body_len]; rfl

theorem edges4 (a b c d : Nat) (hu : Uses 4 u) (elen : u.length = 6) :
    Found (V4 a b c) (W4 a b c d) (u.map (label [a,b,c,d])) :=
  (Block.edges (B:=B4) B4full hu elen).map (label [a,b,c,d])

theorem slot4 (a b c d : Nat) : Visit (V4 a b c) (W4 a b c d) 1 (V5 a b c d) :=
  (Block.visit (B:=B4) (by decide : 1 < B4.len) (by decide : 5 ≤ B4.order)).map
    (label [a,b,c,d])

theorem raw4 (a b c d : Nat) : Supports 6 (V4 a b c) (W4 a b c d) [a,b,c,d] := by
  intro u hu _
  change Uses 4 u at hu
  unfold Target
  rw [List.length_map]
  refine ⟨edges4 a b c d hu, ?_⟩
  intro hk
  unfold Hard at hk
  have := hu.le
  have eq : u.length = 4 ∨ u.length = 5 := by omega
  rcases eq with eq|eq
  · exact (Block.pairs (B:=B4) ok4_4 (by decide) hu eq).map (label [a,b,c,d])
  · exact (Block.pairs (B:=B4) ok4_5 (by decide) hu eq).map (label [a,b,c,d])

def W5 (a b c d e : Nat) := B5.body.map (label [a,b,c,d,e])
theorem closed5 (a b c d e : Nat) : Closed (V5 a b c d) (W5 a b c d e) :=
  B5close.map (label [a,b,c,d,e])

theorem len5 (a b c d e : Nat) : (W5 a b c d e).length = 1800 := by
  rw [W5,List.length_map,Block.body_len]; rfl

theorem edges5 (a b c d e : Nat) (hu : Uses 5 u) (elen : u.length = 6) :
    Found (V5 a b c d) (W5 a b c d e) (u.map (label [a,b,c,d,e])) :=
  (Block.edges (B:=B5) B5full hu elen).map (label [a,b,c,d,e])

theorem raw5 (a b c d e : Nat) : Supports 6 (V5 a b c d) (W5 a b c d e) [a,b,c,d,e] := by
  intro u hu _
  change Uses 5 u at hu
  unfold Target
  rw [List.length_map]
  refine ⟨edges5 a b c d e hu, ?_⟩
  intro hk
  unfold Hard at hk
  have := hu.le
  have eq : u.length = 5 := by omega
  exact (Block.pairs (B:=B5) ok5_5 (by decide) hu eq).map (label [a,b,c,d,e])

/- Sizes of expanded support blocks. -/
def F5 (r : Nat) := 1800 + 120*(r*6)

def F4 (r : Nat) := 1560 + total F5 r

def F3 (r : Nat) := 540 + total F4 r

def F2 (r : Nat) := 62 + total F3 r

def outerSize (r : Nat) := F2 r + (1 + total F2 r)

theorem div5 (r : Nat) : F5 r % 6 = 0 := by
  unfold F5

  omega

theorem div4 (r : Nat) : F4 r % 6 = 0 := by
  unfold F4
  have := total_mod div5 r
  omega

theorem div3 (r : Nat) : F3 r % 6 = 0 := by
  unfold F3
  have := total_mod div4 r
  omega

def S5 (a b c d e r : Nat) := (B5.expand (label [a,b,c,d,e]) (e+1) r hooks).1

theorem exp5 (a b c d e r : Nat) :
    Block.Expansion B5 (label [a,b,c,d,e]) (e+1) r hooks
      (B5.expand (label [a,b,c,d,e]) (e+1) r hooks) :=
  Block.expand_ok (B:=B5) (by decide) B5close hook_bounds (label [a,b,c,d,e]) (e+1) r

theorem sc5 (a b c d e r : Nat) : Closed (V5 a b c d) (S5 a b c d e r) :=
  (exp5 a b c d e r).closed

theorem sl5 (a b c d e r : Nat) : (S5 a b c d e r).length = F5 r :=
  (exp5 a b c d e r).len

theorem ss5 (a b c d e r : Nat) : Supports 6 (V5 a b c d) (S5 a b c d e r) [a,b,c,d,e] :=
  (exp5 a b c d e r).lift.supports (raw5 a b c d e)

theorem lastSupport (a b c d e r f : Nat) (lo : e < f) (hi : f < e+1+r) :
    Supports 6 (V5 a b c d) (S5 a b c d e r) [a,b,c,d,e,f] := by
  intro u hu _
  change Uses 6 u at hu
  have := hu.le
  unfold Target
  rw [List.length_map]
  refine ⟨?_,by unfold Hard; omega⟩
  intro eq
  have ex := (exp5 a b c d e r)
  obtain ⟨i,mem,ov,wh⟩ := Block.ring_hit (B:=B5) (s:=5) (by decide) rotations hu eq
  have h := ex.rings i mem f lo hi _ (wheel_map ov wh)
  rw [show extend 5 (label [a,b,c,d,e]) f = label [a,b,c,d,e,f]
    from extend_eq [a,b,c,d,e] f] at h
  exact h

def S4 (a b c d r : Nat) := splice (W4 a b c d) 1 (chain (S5 a b c d) (d+1) r)

theorem sc4 (a b c d r : Nat) : Closed (V4 a b c) (S4 a b c d r) :=
  splice_closed (closed4 a b c d) (slot4 a b c d) rfl (chain_closed (sc5 a b c d) _ _)

theorem sl4 (a b c d r : Nat) : (S4 a b c d r).length = F4 r := by
  rw [S4,splice_length,len4,chain_length (sl5 a b c d)]; rfl

theorem ss4 (a b c d r : Nat) : Supports 6 (V4 a b c) (S4 a b c d r) [a,b,c,d] :=
  ((liftId 6 _ _).insert (slot4 a b c d) rfl (chain_closed (sc5 a b c d) _ _)
    (by rw [chain_length (sl5 a b c d)]; exact total_mod div5 _)).supports (raw4 a b c d)

theorem child4 (a b c d r e : Nat) (lo : d < e) (hi : e < d+1+r) :
    ∃ p, Placed (V5 a b c d) (S5 a b c d e (d+r-e)) (V4 a b c) (S4 a b c d r) p := by
  obtain ⟨p,h⟩ := chain_member (a:=d+1) (sc5 a b c d) lo hi
  rw [show d+1+r-1-e = d+r-e by omega] at h
  exact ⟨_,h.thenAt (splice_place (slot4 a b c d) rfl _)⟩

def S3 (a b c r : Nat) := splice (W3 a b c) 1 (chain (S4 a b c) (c+1) r)

theorem sc3 (a b c r : Nat) : Closed (V3 a b) (S3 a b c r) :=
  splice_closed (closed3 a b c) (slot3 a b c) rfl (chain_closed (sc4 a b c) _ _)

theorem sl3 (a b c r : Nat) : (S3 a b c r).length = F3 r := by
  rw [S3,splice_length,len3,chain_length (sl4 a b c)]; rfl

theorem ss3 (a b c r : Nat) : Supports 6 (V3 a b) (S3 a b c r) [a,b,c] :=
  ((liftId 6 _ _).insert (slot3 a b c) rfl (chain_closed (sc4 a b c) _ _)
    (by rw [chain_length (sl4 a b c)]; exact total_mod div4 _)).supports (raw3 a b c)

theorem child3 (a b c r d : Nat) (lo : c < d) (hi : d < c+1+r) :
    ∃ p, Placed (V4 a b c) (S4 a b c d (c+r-d)) (V3 a b) (S3 a b c r) p := by
  obtain ⟨p,h⟩ := chain_member (a:=c+1) (sc4 a b c) lo hi
  rw [show c+1+r-1-d = c+r-d by omega] at h
  exact ⟨_,h.thenAt (splice_place (slot3 a b c) rfl _)⟩

end

/-! ## Binary walks and the length of the cycle -/

section

set_option maxRecDepth 6000
variable {v t w u g : W} {a b c d i j k p r q : Nat}

/- Insert at step 5 first, then at step 1. Both numbers refer to
   the unmodified binary template. -/
theorem gate (a b : Nat) : Visit (V2 a) (W2 a b) 5 (V2 b) :=
  (Block.visit (B:=B2) (by decide : 5 < B2.len) (by decide : 5 ≤ B2.order)).map
    (label [a,b])

def frame (a b : Nat) (g : W) := splice (W2 a b) 5 g
def branches (a b r : Nat) := chain (S3 a b) (b+1) r
def binary (a b r : Nat) (g : W) := splice (frame a b g) 1 (branches a b r)
def inner (a b r : Nat) := binary a b r []
def gap (b r : Nat) := [b] ++ chain (inner b) (b+1) r
def outer (b r : Nat) := binary 0 b r (gap b r)
def tour (q : Nat) := [0] ++ chain outer 1 (q-1)

theorem hub (a b : Nat) (h : Closed (V2 b) g) : Visit (V2 a) (frame a b g) 1 (V3 a b) :=
  (slot2 a b).afterSplice (gate a b) rfl h

theorem branches_closed (a b r : Nat) : Closed (V3 a b) (branches a b r) :=
  chain_closed (sc3 a b) _ _

theorem branches_len (a b r : Nat) : (branches a b r).length = total F3 r :=
  chain_length (sl3 a b) _ _

theorem binary_closed (a b r : Nat) (h : Closed (V2 b) g) : Closed (V2 a) (binary a b r g) :=
  splice_closed (splice_closed (closed2 a b) (gate a b) rfl h)
    (hub a b h) rfl (branches_closed a b r)

theorem binary_len (a b r : Nat) (g : W) : (binary a b r g).length = F2 r + g.length := by
  rw [binary,frame,splice_length,splice_length,len2,branches_len,F2]
  omega

theorem binary_lift (a b r : Nat) (h : Closed (V2 b) g) :
    Lift 6 (V2 a) (frame a b g) (binary a b r g) (bump 1 (branches a b r).length) :=
  (liftId 6 _ _).insert (hub a b h) rfl (branches_closed a b r)
    (by rw [branches_len]; exact total_mod div3 r)

theorem binary_edges (a b r : Nat) (h : Closed (V2 b) g) (hu : Uses 2 u) (e : u.length = 6) :
    Found (V2 a) (binary a b r g) (u.map (label [a,b])) := by
  obtain ⟨i,hi⟩ := edges2 a b hu e
  exact ⟨_, (binary_lift a b r h).move (hi.afterSplice (gate a b) rfl h)⟩

theorem child2 (a b r c : Nat) (h : Closed (V2 b) g) (lo : b < c) (hi : c < b+1+r) :
    ∃ p, Placed (V3 a b) (S3 a b c (b+r-c)) (V2 a) (binary a b r g) p ∧
      p%6 = 1 ∧ p+(S3 a b c (b+r-c)).length ≤ 1+total F3 r := by
  obtain ⟨p,pl,md⟩ := chain_place (a:=b+1) (sc3 a b) lo hi
  rw [show b+1+r-1-c = b+r-c by omega] at pl
  have mm := md 0 6 (fun x j => by rw [sl3,div3])
  rw [Nat.mul_zero] at mm
  have le := pl.1
  rw [chain_length (sl3 a b)] at le
  exact ⟨_, pl.thenAt (splice_place (hub a b h) rfl _),by omega,by omega⟩

theorem inner_closed (a b r : Nat) : Closed (V2 a) (inner a b r) :=
  binary_closed a b r (g:=[]) List.prefix_rfl

theorem inner_len (a b r : Nat) : (inner a b r).length = F2 r := by
  rw [inner,binary_len]; rfl

theorem loop_closed (a : Nat) : Closed (V2 a) [a] := ⟨[a],rfl⟩

theorem gap_closed (b r : Nat) : Closed (V2 b) (gap b r) :=
  (loop_closed b).join (chain_closed (inner_closed b) _ _)

theorem gap_len (b r : Nat) : (gap b r).length = 1 + total F2 r := by
  rw [gap,List.length_append,chain_length (inner_len b)]; rfl

theorem outer_closed (b r : Nat) : Closed (V2 0) (outer b r) :=
  binary_closed 0 b r (gap_closed b r)

theorem outer_len (b r : Nat) : (outer b r).length = outerSize r := by
  rw [outer,binary_len,gap_len]; rfl

theorem tour_closed (q : Nat) : Closed (V2 0) (tour q) :=
  (loop_closed 0).join (chain_closed outer_closed _ _)

theorem frame_gap (a b r : Nat) (h : Closed (V2 b) g) :
    Placed (V2 b) g (V2 a) (binary a b r g) (5 + total F3 r) := by
  refine (splice_place (gate a b) rfl g).afterLift (binary_lift a b r h) ?_ ?_
  · intro i
    rw [branches_len,bump,if_neg (by omega : ¬ 5+i < 1)]
    omega
  · rw [binary_len,F2]; omega

theorem F2_mod (r : Nat) : F2 r % 6 = 2 := by
  have := total_mod div3 r
  unfold F2
  omega

theorem inner_place (b r c : Nat) (lo : b < c) (hi : c < b+1+r) :
    ∃ p, Placed (V2 b) (inner b c (b+r-c)) (V2 0) (outer b r) p ∧
      p%6 = (5+1+(c-(b+1))*2)%6 ∧ 5+1+total F3 r ≤ p := by
  obtain ⟨p,pl,md⟩ := chain_place (a:=b+1) (inner_closed b) lo hi
  rw [show b+1+r-1-c = b+r-c by omega] at pl
  have mm := md 2 6 (fun x j => by rw [inner_len,F2_mod])
  have := total_mod div3 r
  have g := (pl.thenAt (placeRight _ [b] _)).thenAt (frame_gap 0 b r (gap_closed b r))
  refine ⟨_,g,?_,?_⟩ <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem outer_place (q b : Nat) (lo : 0 < b) (hi : b < q) :
    ∃ p, Placed (V2 0) (outer b (q-1-b)) (V2 0) (tour q) p := by
  obtain ⟨p,pl⟩ := chain_member (a:=1) (r:=q-1) outer_closed lo (by omega : b < 1+(q-1))
  rw [show 1+(q-1)-1-b = q-1-b by omega] at pl
  exact ⟨_,pl.thenAt (placeRight _ [0] _)⟩

theorem loop_visit (b : Nat) : Visit (V2 b) [b] 0 (List.replicate 6 b) :=
  ⟨by simp,by simp [V2],List.prefix_rfl⟩

theorem starts_zero (q : Nat) : Visit (V2 0) (tour q) 0 (List.replicate 6 0) :=
  (loop_visit 0).front (chain_closed outer_closed _ _)

theorem loops (q x : Nat) (hx : x < q) :
    Found (V2 0) (tour q) (List.replicate 6 x) := by
  by_cases e : x = 0
  · subst x; exact ⟨_,starts_zero q⟩
  obtain ⟨p,pl⟩ := outer_place q x (by omega) hx
  exact (frame_gap 0 x _ (gap_closed x (q-1-x)) |>.thenAt pl).found
    ⟨_,(loop_visit x).front (chain_closed (inner_closed x) _ _)⟩

/- Forward differences of r^6. Summing the child lengths recovers the exact period. -/

theorem poly5 (r : Nat) : F5 r = 1800 + 720*r := by
  unfold F5
  grind

theorem poly4 (r : Nat) : F4 r = 1560 + 1440*r + 360*r^2 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : F4 (r+1) = F4 r + F5 r := by unfold F4; rw [total]; omega
    rw [e,ih,poly5]
    grind

theorem poly3 (r : Nat) : F3 r = 540 + 900*r + 540*r^2 + 120*r^3 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : F3 (r+1) = F3 r + F4 r := by unfold F3; rw [total]; omega
    rw [e,ih,poly4]
    grind

theorem poly2 (r : Nat) : F2 r = 62 + 180*r + 210*r^2 + 120*r^3 + 30*r^4 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : F2 (r+1) = F2 r + F3 r := by unfold F2; rw [total]; omega
    rw [e,ih,poly3]
    grind

theorem firstDiff (r : Nat) : 1 + total F2 r = 1 + 6*r + 15*r^2 + 20*r^3 + 15*r^4 + 6*r^5 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [total,poly2]
    have hh : 1 + (62 + 180*r + 210*r^2 + 120*r^3 + 30*r^4 + total F2 r) =
        (62 + 180*r + 210*r^2 + 120*r^3 + 30*r^4) + (1 + total F2 r) := by omega
    rw [hh,ih]
    grind

theorem period (q : Nat) (hq : 0 < q) : (tour q).length = q^6 := by
  have h : ∀ r, 1 + total outerSize r = (r+1)^6 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [total, show 1 + (outerSize r + total outerSize r) =
        outerSize r + (1 + total outerSize r) by omega, ih, outerSize, firstDiff, poly2]
      grind
  rw [tour,List.length_append,chain_length outer_len]
  change 1 + total outerSize (q-1) = _
  rw [h,Nat.sub_add_cancel hq]

end

/-! ## Locating an arbitrary support -/

section

variable {v t w u g : W} {a b c d i j k p r q : Nat}

theorem place_pair (hab : a < b) (hb : b < q) :
    ∃ g p, Closed (V2 b) g ∧ (g = [] ∨ g = gap b (q-1-b)) ∧
      Placed (V2 a) (binary a b (q-1-b) g) (V2 0) (tour q) p := by
  by_cases h : a = 0
  · subst a
    obtain ⟨p,pl⟩ := outer_place q b hab hb
    exact ⟨_,p,gap_closed _ _,Or.inr rfl,pl⟩
  obtain ⟨p,pl⟩ := outer_place q a (by omega) (by omega)
  obtain ⟨x,px,_,_⟩ := inner_place a (q-1-a) b hab (by omega)
  rw [show a+(q-1-a)-b = q-1-b by omega] at px
  exact ⟨[],_,List.prefix_rfl,Or.inl rfl,px.thenAt pl⟩

theorem adjacent {a b : Nat} {l : W} (h : (a::b::l).Pairwise (· < ·)) : a < b :=
  (List.pairwise_cons.mp h).1 b (by simp)

theorem rich_of_binary
    (two : ∀ a b, a < b → b < q → Supports 6 (V2 0) (tour q) [a,b]) :
    Rich 6 q (V2 0) (tour q) := by
  intro A inc ov lo hi
  cases A with
  | nil => simp at lo
  | cons a A =>
    cases A with
    | nil => simp at lo
    | cons b A =>
      have hab := adjacent inc
      have hb := ov b (by simp)
      cases A with
      | nil => exact two a b hab hb
      | cons c A =>
        obtain ⟨g,p,cg,_,pl⟩ := place_pair hab hb
        have hbc := adjacent inc.tail
        have hc := ov c (by simp)
        obtain ⟨_,pc,_,_⟩ := child2 a b (q-1-b) c cg hbc (by omega)
        rw [show b+(q-1-b)-c = q-1-c by omega] at pc
        have top3 := pc.thenAt pl

        cases A with
        | nil => exact top3.supports (ss3 a b c _)
        | cons d A =>
          have hcd := adjacent inc.tail.tail
          have hd := ov d (by simp)
          obtain ⟨_,pd⟩ := child3 a b c (q-1-c) d hcd (by omega)
          rw [show c+(q-1-c)-d = q-1-d by omega] at pd
          have top4 := pd.thenAt top3
          cases A with
          | nil => exact top4.supports (ss4 a b c d _)
          | cons e A =>
            have hde := adjacent inc.tail.tail.tail
            have he := ov e (by simp)
            obtain ⟨_,pe⟩ := child4 a b c d (q-1-d) e hde (by omega)
            rw [show d+(q-1-d)-e = q-1-e by omega] at pe
            have top5 := pe.thenAt top4
            cases A with
            | nil => exact top5.supports (ss5 a b c d e _)
            | cons f A =>
              have hef := adjacent inc.tail.tail.tail.tail
              have hf := ov f (by simp)
              cases A with
              | cons x A => simp at hi
              | nil => exact top5.supports (lastSupport a b c d e _ f hef (by omega))

end

/-! ## Binary prefix witnesses and the main theorem -/

section

variable {v t w u g : W} {a b c d i j k p r q : Nat}

/- The four straddling pairs have length five and even nonzero
   difference. The remaining pairs lie entirely after the splice. -/
def binaryBits (k : Nat) (ps : List (Nat × Nat)) :=
  unionBits (fun (i,j) =>
    if i < j ∧ j < B2.len ∧ 6-k ≤ (j-i)%6 ∧ (j-i)%6 ≤ k ∧
      (5 ≤ i ∨ (k = 5 ∧ 5 ≤ j ∧ (j-i)%2 = 0)) ∧ B2.part i k = B2.part j k
    then flag 2 (B2.part i k) else 0) ps

def binary4 : List (Nat × Nat) := [
  (28,42),(17,20),(37,47),(35,44),(21,30),(32,59),(12,38),(26,41),
  (16,19),(9,24),(31,58),(15,60),(8,53),(7,39)]

theorem binary4_ok : complete 2 4 (binaryBits 4 binary4) := by
  unfold complete; decide +kernel

def binary5 : List (Nat × Nat) := [
  (1,27),(28,42),(2,46),(17,43),(20,29),(47,51),(3,37),(25,44),
  (18,35),(21,23),(10,30),(48,59),(32,52),(38,55),(4,12),(26,61),
  (41,45),(16,19),(36,50),(24,34),(9,22),(31,58),(11,54),(40,60),
  (15,49),(8,33),(53,57),(14,39),(7,56),(6,13)]

theorem binary5_ok : complete 2 5 (binaryBits 5 binary5) := by
  unfold complete; decide +kernel

theorem odd_gap (b r : Nat) : (gap b r).length%2 = 1 := by
  have h := total_mod (F:=F2) (n:=2) (fun j => by have := F2_mod j; omega) r
  rw [gap_len]; omega

theorem binary_witness {ps : List (Nat × Nat)} (cert : complete 2 k (binaryBits k ps))
    (hu : Uses 2 u) (eq : u.length = k) (hk : k ≤ 5)
    (cl : Closed (V2 b) g) (odd : g = [] ∨ g.length%2 = 1) :
    Pair 6 (V2 a) (frame a b g) (u.map (label [a,b])) := by
  obtain ⟨⟨i,j⟩,_,h⟩ := union_mem (full_bit hu eq cert)
  simp only at h
  split at h
  next good =>
    obtain ⟨lt,le,lo,up,robust,same⟩ := good
    have hi : Visit B2.root B2.body i u := by
      rw [flag_eq hu.1 (eq.trans (B2.part_len i k).symm) h]
      exact Block.visit (Nat.lt_trans lt le) (by change k ≤ 6; omega)
    have hj : Visit B2.root B2.body j u := by
      rw [flag_eq hu.1 (eq.trans (B2.part_len i k).symm) h,same]
      exact Block.visit le (by change k ≤ 6; omega)
    refine ⟨_,_,(hi.map (label [a,b])).afterSplice (gate a b) rfl cl,
      (hj.map (label [a,b])).afterSplice (gate a b) rfl cl,?_⟩
    rw [List.length_map,eq]
    have evenOrOdd : g.length = 0 ∨ g.length%2 = 1 := by simpa using odd
    simp [Gap,low,bump]
    split <;> split <;> omega
  next => simp at h

theorem binary_support (hab : a < b) (hb : b < q) :
    Supports 6 (V2 0) (tour q) [a,b] := by
  obtain ⟨g,p,cl,hg,pl⟩ := place_pair hab hb
  have odd : g = [] ∨ g.length%2 = 1 := by
    rcases hg with e|e
    · exact Or.inl e
    · rw [e]
      exact Or.inr (odd_gap _ _)
  apply pl.supports
  intro u hu _
  change Uses 2 u at hu
  unfold Target
  rw [List.length_map]
  refine ⟨binary_edges a b _ cl hu, ?_⟩
  intro hk
  apply (binary_lift a b _ cl).pair
  unfold Hard at hk
  have cases : u.length = 4 ∨ u.length = 5 := by omega
  rcases cases with e|e
  · exact binary_witness binary4_ok hu e (by decide) cl odd
  · exact binary_witness binary5_ok hu e (by decide) cl odd

theorem built (q : Nat) (hq : 3 ≤ q) : Built 6 q (V2 0) (tour q) :=
  ⟨period q (by omega),rfl,tour_closed q,loops q,rich_of_binary (fun _ _ => binary_support)⟩

/-- The specified cut starts at the unique all-zero window. -/
theorem orderSix (q : Nat) (hq : 3 ≤ q) :
    (tour q).length = q^6 ∧ Occurs (linear (tour q) 0 6) 0 [0,0,0,0,0,0] ∧
    Optimal q 6 (linear (tour q) 0 6) := by
  have h := built q hq
  have len := h.len
  have := Nat.pow_le_pow_left hq 6
  refine ⟨len,?_,atSix h hq⟩
  exact (starts_zero q).linear_at (a:=0) (n:=6) h.closed h.root (by omega) (by omega)

#print axioms orderSix

end

end OrderSix
