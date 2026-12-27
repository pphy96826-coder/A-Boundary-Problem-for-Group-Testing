import Budget.TightLink01

namespace HHW.Budget.Joint.TightProof

set_option maxHeartbeats 60000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated certificate. All reductions are checked by the kernel. -/
theorem c1200 : goal 26 67108863 8 17 7 6 4 [192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 16 7 6 4 [192, 96, 48, 24, 9, 7] 384 (by decide +kernel) c1184 c1199

theorem c1201 : goal 26 67092551 4 10 5 4 4 [65, 7] :=
  @splitRule 26 67092551 4 9 5 4 4 [65, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p727 (by decide) (by decide) (by decide)) p728

theorem c1202 : goal 26 67107911 4 10 5 3 4 [15360, 65, 7] :=
  @splitRule 26 67107911 4 9 5 3 4 [15360, 65, 7] 1088 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p729 (by decide) (by decide) (by decide)) p730

theorem c1203 : goal 26 67107911 4 11 6 4 4 [65, 7] :=
  @splitRule 26 67107911 4 10 6 4 4 [65, 7] 15360 (by decide +kernel) c1201 c1202

theorem c1204 : goal 26 67107911 4 12 7 5 4 [7] :=
  @splitRule 26 67107911 4 11 7 5 4 [7] 65 (by decide +kernel) c1058 (expand (k' := 7) (z' := 5) (w' := 4) c1203 (by decide) (by decide) (by decide))

theorem c1205 : goal 26 67107943 5 12 7 5 4 [96, 48, 7] :=
  @pinRule 26 67107943 4 12 7 5 4 [96, 48, 7] 5 rfl c1204

theorem c1206 : goal 26 67107951 6 12 7 5 4 [96, 48, 24, 9, 7] :=
  @pinRule 26 67107951 5 12 7 5 4 [96, 48, 24, 9, 7] 3 rfl c1205

theorem c1207 : goal 26 67107919 4 10 6 4 4 [7232, 9, 7] :=
  @splitRule 26 67107919 4 9 6 4 4 [7232, 9, 7] 72 (by decide +kernel) p731 (expand (k' := 6) (z' := 4) (w' := 4) p732 (by decide) (by decide) (by decide))

theorem c1208 : goal 26 67107919 4 11 7 5 4 [9, 7] :=
  @splitRule 26 67107919 4 10 7 5 4 [9, 7] 7232 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c516 (by decide) (by decide) (by decide)) c1207

theorem c1209 : goal 26 67107951 5 12 7 5 4 [96, 9, 7] :=
  @pairRule 26 67107951 4 11 7 5 4 [96, 9, 7] 5 6 (by decide) rfl c1208

theorem c1210 : goal 26 67107967 6 12 7 5 4 [16, 96, 48, 24, 9, 7] :=
  @pinRule 26 67107967 5 12 7 5 4 [16, 96, 48, 24, 9, 7] 4 rfl c1209

theorem c1211 : goal 26 67107967 6 13 7 5 4 [96, 48, 24, 9, 7] :=
  @splitRule 26 67107967 6 12 7 5 4 [96, 48, 24, 9, 7] 16 (by decide +kernel) c1206 c1210

theorem c1212 : goal 26 67108479 7 13 7 5 4 [1536, 768, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108479 6 13 7 5 4 [1536, 768, 96, 48, 24, 9, 7] 9 rfl c1211

theorem c1213 : goal 26 67108607 8 13 7 5 4 [1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108607 7 13 7 5 4 [1536, 768, 384, 192, 96, 48, 24, 9, 7] 7 rfl c1212

theorem c1214 : goal 26 67106952 3 10 7 5 4 [] :=
  @splitRule 26 67106952 3 9 7 5 4 [] 6280 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p566 (by decide) (by decide) (by decide)) p733

theorem c1215 : goal 26 67107016 4 10 7 5 4 [192, 96] :=
  @pinRule 26 67107016 3 10 7 5 4 [192, 96] 6 rfl c1214

theorem c1216 : goal 26 67107032 5 10 7 5 4 [192, 96, 48, 24] :=
  @pinRule 26 67107032 4 10 7 5 4 [192, 96, 48, 24] 4 rfl c1215

theorem c1217 : goal 26 67108088 5 9 6 4 4 [2056, 1056, 192, 96, 48, 24] :=
  @splitRule 26 67108088 5 8 6 4 4 [2056, 1056, 192, 96, 48, 24] 128 (by decide +kernel) p735 (expand (k' := 6) (z' := 4) (w' := 4) p736 (by decide) (by decide) (by decide))

theorem c1218 : goal 26 67108088 5 10 6 4 4 [1056, 192, 96, 48, 24] :=
  @splitRule 26 67108088 5 9 6 4 4 [1056, 192, 96, 48, 24] 2056 (by decide +kernel) p734 c1217

theorem c1219 : goal 26 67108088 5 11 7 5 4 [192, 96, 48, 24] :=
  @splitRule 26 67108088 5 10 7 5 4 [192, 96, 48, 24] 1056 (by decide +kernel) c1216 (expand (k' := 7) (z' := 5) (w' := 4) c1218 (by decide) (by decide) (by decide))

theorem c1220 : goal 26 67108089 6 11 7 5 4 [192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108089 5 11 7 5 4 [192, 96, 48, 24, 9, 7] 0 rfl c1219

theorem c1221 : goal 26 67107056 4 9 6 4 4 [192, 96, 48] :=
  @splitRule 26 67107056 4 8 6 4 4 [192, 96, 48] 6160 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p737 (by decide) (by decide) (by decide)) p738

theorem c1222 : goal 26 67107064 5 9 6 4 4 [192, 96, 48, 24, 9] :=
  @pinRule 26 67107064 4 9 6 4 4 [192, 96, 48, 24, 9] 3 rfl c1221

theorem c1223 : goal 26 67108093 5 9 6 3 4 [1029, 192, 96, 48, 24, 9] :=
  @splitRule 26 67108093 5 8 6 3 4 [1029, 192, 96, 48, 24, 9] 12 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 4) p739 (by decide) (by decide) (by decide)) p740

theorem c1224 : goal 26 67108093 5 10 7 4 4 [192, 96, 48, 24, 9] :=
  @splitRule 26 67108093 5 9 7 4 4 [192, 96, 48, 24, 9] 1029 (by decide +kernel) c1222 c1223

theorem c1225 : goal 26 67108095 6 11 7 4 4 [6, 192, 96, 48, 24, 9, 7] :=
  @pairRule 26 67108095 5 10 7 4 4 [6, 192, 96, 48, 24, 9, 7] 1 2 (by decide) rfl c1224

theorem c1226 : goal 26 67108095 6 12 7 5 4 [192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108095 6 11 7 5 4 [192, 96, 48, 24, 9, 7] 6 (by decide +kernel) c1220 (expand (k' := 7) (z' := 5) (w' := 4) c1225 (by decide) (by decide) (by decide))

theorem c1227 : goal 26 67108607 7 13 7 5 4 [1536, 192, 96, 48, 24, 9, 7] :=
  @pairRule 26 67108607 6 12 7 5 4 [1536, 192, 96, 48, 24, 9, 7] 9 10 (by decide) rfl c1226

theorem c1228 : goal 26 67108863 8 13 7 5 4 [256, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108863 7 13 7 5 4 [256, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 8 rfl c1227

theorem c1229 : goal 26 67108863 8 14 7 5 4 [1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 13 7 5 4 [1536, 768, 384, 192, 96, 48, 24, 9, 7] 256 (by decide +kernel) c1213 c1228

theorem c1230 : goal 26 67108744 5 10 6 4 4 [520, 3072, 1536, 768, 384] :=
  @splitRule 26 67108744 5 9 6 4 4 [520, 3072, 1536, 768, 384] 4224 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p742 (by decide) (by decide) (by decide)) p743

theorem c1231 : goal 26 67108744 5 11 6 5 4 [3072, 1536, 768, 384] :=
  @splitRule 26 67108744 5 10 6 5 4 [3072, 1536, 768, 384] 520 (by decide +kernel) p741 (expand (k' := 6) (z' := 5) (w' := 4) c1230 (by decide) (by decide) (by decide))

theorem c1232 : goal 26 67108808 6 11 6 5 4 [3072, 1536, 768, 384, 192, 96] :=
  @pinRule 26 67108808 5 11 6 5 4 [3072, 1536, 768, 384, 192, 96] 6 rfl c1231

theorem c1233 : goal 26 67108824 7 11 6 5 4 [3072, 1536, 768, 384, 192, 96, 48, 24] :=
  @pinRule 26 67108824 6 11 6 5 4 [3072, 1536, 768, 384, 192, 96, 48, 24] 4 rfl c1232

theorem c1234 : goal 26 67108816 5 10 5 4 4 [3072, 1536, 768, 384, 192] :=
  @splitRule 26 67108816 5 9 5 4 4 [3072, 1536, 768, 384, 192] 4176 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p744 (by decide) (by decide) (by decide)) p745

theorem c1235 : goal 26 67108824 6 11 5 4 4 [3072, 1536, 768, 384, 192, 24] :=
  @pairRule 26 67108824 5 10 5 4 4 [3072, 1536, 768, 384, 192, 24] 3 4 (by decide) rfl c1234

theorem c1236 : goal 26 67108856 7 11 5 4 4 [32, 3072, 1536, 768, 384, 192, 96, 48, 24] :=
  @pinRule 26 67108856 6 11 5 4 4 [32, 3072, 1536, 768, 384, 192, 96, 48, 24] 5 rfl c1235

theorem c1237 : goal 26 67108856 7 12 6 5 4 [3072, 1536, 768, 384, 192, 96, 48, 24] :=
  @splitRule 26 67108856 7 11 6 5 4 [3072, 1536, 768, 384, 192, 96, 48, 24] 32 (by decide +kernel) c1233 (expand (k' := 6) (z' := 5) (w' := 4) c1236 (by decide) (by decide) (by decide))

theorem c1238 : goal 26 67108857 8 12 6 5 4 [3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108857 7 12 6 5 4 [3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 0 rfl c1237

theorem c1239 : goal 26 67108804 5 10 5 4 4 [3072, 1536, 768, 384, 192] :=
  @splitRule 26 67108804 5 9 5 4 4 [3072, 1536, 768, 384, 192] 4164 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p744 (by decide) (by decide) (by decide)) p746

theorem c1240 : goal 26 67108836 6 10 5 4 4 [3072, 1536, 768, 384, 192, 96, 48] :=
  @pinRule 26 67108836 5 10 5 4 4 [3072, 1536, 768, 384, 192, 96, 48] 5 rfl c1239

theorem c1241 : goal 26 67108844 7 10 5 4 4 [3072, 1536, 768, 384, 192, 96, 48, 24, 9] :=
  @pinRule 26 67108844 6 10 5 4 4 [3072, 1536, 768, 384, 192, 96, 48, 24, 9] 3 rfl c1240

theorem c1242 : goal 26 67108861 7 9 6 3 4 [160, 17, 3072, 1536, 768, 384, 192, 96, 48, 24, 9] :=
  @splitRule 26 67108861 7 8 6 3 4 [160, 17, 3072, 1536, 768, 384, 192, 96, 48, 24, 9] 14340 (by decide +kernel) p748 p749

theorem c1243 : goal 26 67108861 7 10 6 3 4 [17, 3072, 1536, 768, 384, 192, 96, 48, 24, 9] :=
  @splitRule 26 67108861 7 9 6 3 4 [17, 3072, 1536, 768, 384, 192, 96, 48, 24, 9] 160 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 4) p747 (by decide) (by decide) (by decide)) c1242

theorem c1244 : goal 26 67108861 7 11 6 4 4 [3072, 1536, 768, 384, 192, 96, 48, 24, 9] :=
  @splitRule 26 67108861 7 10 6 4 4 [3072, 1536, 768, 384, 192, 96, 48, 24, 9] 17 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) c1241 (by decide) (by decide) (by decide)) (expand (k' := 6) (z' := 4) (w' := 4) c1243 (by decide) (by decide) (by decide))

theorem c1245 : goal 26 67108863 8 12 6 4 4 [6, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @pairRule 26 67108863 7 11 6 4 4 [6, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 1 2 (by decide) rfl c1244

theorem c1246 : goal 26 67108863 8 13 6 5 4 [3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 12 6 5 4 [3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 6 (by decide +kernel) c1238 (expand (k' := 6) (z' := 5) (w' := 4) c1245 (by decide) (by decide) (by decide))

theorem c1247 : goal 26 67101183 6 11 5 4 4 [384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67101183 6 10 5 4 4 [384, 192, 96, 48, 24, 9, 7] 6 (by decide +kernel) p750 (expand (k' := 5) (z' := 4) (w' := 4) p751 (by decide) (by decide) (by decide))

theorem c1248 : goal 26 67103231 7 11 5 4 4 [6144, 3072, 384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67103231 6 11 5 4 4 [6144, 3072, 384, 192, 96, 48, 24, 9, 7] 11 rfl c1247

theorem c1249 : goal 26 67103743 8 11 5 4 4 [6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67103743 7 11 5 4 4 [6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 9 rfl c1248

theorem c1250 : goal 26 67108863 8 9 4 2 4 [8448, 514, 5120, 6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 8 4 2 4 [8448, 514, 5120, 6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 36 (by decide +kernel) p754 (expand (k' := 4) (z' := 2) (w' := 4) p755 (by decide) (by decide) (by decide))

theorem c1251 : goal 26 67108863 8 10 4 2 4 [514, 5120, 6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 9 4 2 4 [514, 5120, 6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 8448 (by decide +kernel) p753 c1250

theorem c1252 : goal 26 67108863 8 11 4 3 4 [5120, 6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 10 4 3 4 [5120, 6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 514 (by decide +kernel) p752 (expand (k' := 4) (z' := 3) (w' := 4) c1251 (by decide) (by decide) (by decide))

theorem c1253 : goal 26 67108863 8 12 5 4 4 [6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 11 5 4 4 [6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 5120 (by decide +kernel) c1249 (expand (k' := 5) (z' := 4) (w' := 4) c1252 (by decide) (by decide) (by decide))

theorem c1254 : goal 26 67108855 7 10 3 2 4 [12288, 6144, 3072, 1536, 768, 384, 192, 96, 48, 7] :=
  @splitRule 26 67108855 7 9 3 2 4 [12288, 6144, 3072, 1536, 768, 384, 192, 96, 48, 7] 17 (by decide +kernel) p757 p758

theorem c1255 : goal 26 67108863 8 10 3 2 4 [8, 12288, 6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108863 7 10 3 2 4 [8, 12288, 6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 3 rfl c1254

theorem c1256 : goal 26 67108863 8 11 4 3 4 [12288, 6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 10 4 3 4 [12288, 6144, 3072, 1536, 768, 384, 192, 96, 48, 24, 9, 7] 8 (by decide +kernel) p756 (expand (k' := 4) (z' := 3) (w' := 4) c1255 (by decide) (by decide) (by decide))

theorem c1257 : goal 26 66846783 5 11 3 2 4 [56, 7] :=
  @splitRule 26 66846783 5 10 3 2 4 [56, 7] 262145 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p764 (by decide) (by decide) (by decide)) p765

theorem c1258 : goal 26 66977855 6 12 3 2 4 [393216, 56, 7] :=
  @pairRule 26 66977855 5 11 3 2 4 [393216, 56, 7] 17 18 (by decide) rfl c1257

theorem c1259 : goal 26 66977855 6 13 3 2 4 [56, 7] :=
  @splitRule 26 66977855 6 12 3 2 4 [56, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p763 (by decide) (by decide) (by decide)) c1258

theorem c1260 : goal 26 67043391 5 12 3 2 4 [56, 7] :=
  @splitRule 26 67043391 5 11 3 2 4 [56, 7] 196608 (by decide +kernel) c1257 (expand (k' := 3) (z' := 2) (w' := 4) p766 (by decide) (by decide) (by decide))

theorem c1261 : goal 26 67076159 6 13 3 2 4 [98304, 56, 7] :=
  @pairRule 26 67076159 5 12 3 2 4 [98304, 56, 7] 15 16 (by decide) rfl c1260

theorem c1262 : goal 26 67076159 6 14 3 2 4 [56, 7] :=
  @splitRule 26 67076159 6 13 3 2 4 [56, 7] 98304 (by decide +kernel) c1259 c1261

theorem c1263 : goal 26 67092543 7 15 3 2 4 [49152, 56, 7] :=
  @pairRule 26 67092543 6 14 3 2 4 [49152, 56, 7] 14 15 (by decide) rfl c1262

theorem c1264 : goal 26 67092543 7 16 3 2 4 [56, 7] :=
  @splitRule 26 67092543 7 15 3 2 4 [56, 7] 49152 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p762 (by decide) (by decide) (by decide)) c1263

theorem c1265 : goal 26 67092607 8 16 3 2 4 [64, 65, 56, 7] :=
  @pinRule 26 67092607 7 16 3 2 4 [64, 65, 56, 7] 6 rfl c1264

theorem c1266 : goal 26 67092607 8 17 3 2 4 [65, 56, 7] :=
  @splitRule 26 67092607 8 16 3 2 4 [65, 56, 7] 64 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p761 (by decide) (by decide) (by decide)) c1265

theorem c1267 : goal 26 66977919 7 13 3 2 4 [64, 65, 56, 7] :=
  @pinRule 26 66977919 6 13 3 2 4 [64, 65, 56, 7] 6 rfl c1259

theorem c1268 : goal 26 66977919 7 14 3 2 4 [65, 56, 7] :=
  @splitRule 26 66977919 7 13 3 2 4 [65, 56, 7] 64 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p767 (by decide) (by decide) (by decide)) c1267

theorem c1269 : goal 26 67043455 6 11 3 3 4 [131080, 65538, 65, 56, 7] :=
  @splitRule 26 67043455 6 10 3 3 4 [131080, 65538, 65, 56, 7] 20 (by decide +kernel) p770 (expand (k' := 3) (z' := 3) (w' := 4) p771 (by decide) (by decide) (by decide))

theorem c1270 : goal 26 67043455 6 12 3 3 4 [65538, 65, 56, 7] :=
  @splitRule 26 67043455 6 11 3 3 4 [65538, 65, 56, 7] 131080 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p769 (by decide) (by decide) (by decide)) c1269

theorem c1271 : goal 26 67043455 6 13 3 3 4 [65, 56, 7] :=
  @splitRule 26 67043455 6 12 3 3 4 [65, 56, 7] 65538 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p768 (by decide) (by decide) (by decide)) c1270

theorem c1272 : goal 26 67076223 7 14 3 3 4 [98304, 65, 56, 7] :=
  @pairRule 26 67076223 6 13 3 3 4 [98304, 65, 56, 7] 15 16 (by decide) rfl c1271

theorem c1273 : goal 26 67076223 7 15 3 3 4 [65, 56, 7] :=
  @splitRule 26 67076223 7 14 3 3 4 [65, 56, 7] 98304 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c1268 (by decide) (by decide) (by decide)) c1272

theorem c1274 : goal 26 67043453 5 11 5 4 4 [65, 56, 7] :=
  @splitRule 26 67043453 5 10 5 4 4 [65, 56, 7] 68 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p772 (by decide) (by decide) (by decide)) p773

theorem c1275 : goal 26 67076221 6 12 5 4 4 [98304, 65, 56, 7] :=
  @pairRule 26 67076221 5 11 5 4 4 [98304, 65, 56, 7] 15 16 (by decide) rfl c1274

theorem c1276 : goal 26 67076221 6 13 5 4 4 [65, 56, 7] :=
  @splitRule 26 67076221 6 12 5 4 4 [65, 56, 7] 98304 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p768 (by decide) (by decide) (by decide)) c1275

theorem c1277 : goal 26 67092607 6 13 4 3 4 [16386, 65, 56, 7] :=
  @splitRule 26 67092607 6 12 4 3 4 [16386, 65, 56, 7] 64 (by decide +kernel) p774 p775

theorem c1278 : goal 26 67092607 6 14 5 4 4 [65, 56, 7] :=
  @splitRule 26 67092607 6 13 5 4 4 [65, 56, 7] 16386 (by decide +kernel) c1276 (expand (k' := 5) (z' := 4) (w' := 4) c1277 (by decide) (by decide) (by decide))

theorem c1279 : goal 26 67100799 7 15 5 4 4 [24576, 65, 56, 7] :=
  @pairRule 26 67100799 6 14 5 4 4 [24576, 65, 56, 7] 13 14 (by decide) rfl c1278

theorem c1280 : goal 26 67100799 7 16 5 4 4 [65, 56, 7] :=
  @splitRule 26 67100799 7 15 5 4 4 [65, 56, 7] 24576 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1273 (by decide) (by decide) (by decide)) c1279

theorem c1281 : goal 26 67104895 8 17 5 4 4 [12288, 65, 56, 7] :=
  @pairRule 26 67104895 7 16 5 4 4 [12288, 65, 56, 7] 12 13 (by decide) rfl c1280

theorem c1282 : goal 26 67104895 8 18 5 4 4 [65, 56, 7] :=
  @splitRule 26 67104895 8 17 5 4 4 [65, 56, 7] 12288 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1266 (by decide) (by decide) (by decide)) c1281

theorem c1283 : goal 26 67092605 7 14 5 4 4 [49152, 65, 56, 7] :=
  @pairRule 26 67092605 6 13 5 4 4 [49152, 65, 56, 7] 14 15 (by decide) rfl c1276

theorem c1284 : goal 26 67092605 7 15 5 4 4 [65, 56, 7] :=
  @splitRule 26 67092605 7 14 5 4 4 [65, 56, 7] 49152 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p776 (by decide) (by decide) (by decide)) c1283

theorem c1285 : goal 26 67100797 6 13 4 3 4 [8196, 65, 56, 7] :=
  @splitRule 26 67100797 6 12 4 3 4 [8196, 65, 56, 7] 16392 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p778 (by decide) (by decide) (by decide)) p779

theorem c1286 : goal 26 67100797 6 14 4 3 4 [65, 56, 7] :=
  @splitRule 26 67100797 6 13 4 3 4 [65, 56, 7] 8196 (by decide +kernel) p777 c1285

theorem c1287 : goal 26 67104893 7 15 4 3 4 [12288, 65, 56, 7] :=
  @pairRule 26 67104893 6 14 4 3 4 [12288, 65, 56, 7] 12 13 (by decide) rfl c1286

theorem c1288 : goal 26 67104893 7 16 5 4 4 [65, 56, 7] :=
  @splitRule 26 67104893 7 15 5 4 4 [65, 56, 7] 12288 (by decide +kernel) c1284 (expand (k' := 5) (z' := 4) (w' := 4) c1287 (by decide) (by decide) (by decide))

theorem c1289 : goal 26 67104812 5 10 4 3 4 [36864, 28672, 12, 56] :=
  @splitRule 26 67104812 5 9 4 3 4 [36864, 28672, 12, 56] 8196 (by decide +kernel) p783 (expand (k' := 4) (z' := 3) (w' := 4) p784 (by decide) (by decide) (by decide))

theorem c1290 : goal 26 67104812 5 11 4 3 4 [28672, 12, 56] :=
  @splitRule 26 67104812 5 10 4 3 4 [28672, 12, 56] 36864 (by decide +kernel) p782 c1289

theorem c1291 : goal 26 67104812 5 12 5 4 4 [12, 56] :=
  @splitRule 26 67104812 5 11 5 4 4 [12, 56] 28672 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p781 (by decide) (by decide) (by decide)) c1290

theorem c1292 : goal 26 67106876 5 11 4 3 4 [12320, 2064, 12, 56] :=
  @splitRule 26 67106876 5 10 4 3 4 [12320, 2064, 12, 56] 16416 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p786 (by decide) (by decide) (by decide)) p787

theorem c1293 : goal 26 67106876 5 12 5 4 4 [2064, 12, 56] :=
  @splitRule 26 67106876 5 11 5 4 4 [2064, 12, 56] 12320 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p785 (by decide) (by decide) (by decide)) c1292

theorem c1294 : goal 26 67106876 5 13 5 4 4 [12, 56] :=
  @splitRule 26 67106876 5 12 5 4 4 [12, 56] 2064 (by decide +kernel) c1291 c1293

theorem c1295 : goal 26 67106876 5 14 5 4 4 [56] :=
  @splitRule 26 67106876 5 13 5 4 4 [56] 12 (by decide +kernel) p780 c1294

theorem c1296 : goal 26 67106878 6 15 5 4 4 [2050, 56] :=
  @pairRule 26 67106878 5 14 5 4 4 [2050, 56] 1 11 (by decide) rfl c1295

theorem c1297 : goal 26 67106879 7 15 5 4 4 [2050, 65, 56, 7] :=
  @pinRule 26 67106879 6 15 5 4 4 [2050, 65, 56, 7] 0 rfl c1296

theorem c1298 : goal 26 67102782 6 13 4 3 4 [8196, 2050, 56, 7] :=
  @splitRule 26 67102782 6 12 4 3 4 [8196, 2050, 56, 7] 16392 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p789 (by decide) (by decide) (by decide)) p790

theorem c1299 : goal 26 67102782 6 14 4 3 4 [2050, 56, 7] :=
  @splitRule 26 67102782 6 13 4 3 4 [2050, 56, 7] 8196 (by decide +kernel) p788 c1298

theorem c1300 : goal 26 67098679 6 13 3 3 4 [4097, 2050, 56, 7] :=
  @pairRule 26 67098679 5 12 3 3 4 [4097, 2050, 56, 7] 4 5 (by decide) rfl c62

theorem c1301 : goal 26 67098683 6 12 4 3 4 [8200, 4097, 2050, 56, 7] :=
  @pinRule 26 67098683 5 12 4 3 4 [8200, 4097, 2050, 56, 7] 3 rfl c64

theorem c1302 : goal 26 67106879 6 11 3 3 4 [16388, 8196, 8200, 4097, 2050, 56, 7] :=
  @splitRule 26 67106879 6 10 3 3 4 [16388, 8196, 8200, 4097, 2050, 56, 7] 2048 (by decide +kernel) p792 p793

theorem c1303 : goal 26 67106879 6 12 3 3 4 [8196, 8200, 4097, 2050, 56, 7] :=
  @splitRule 26 67106879 6 11 3 3 4 [8196, 8200, 4097, 2050, 56, 7] 16388 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p791 (by decide) (by decide) (by decide)) c1302

theorem c1304 : goal 26 67106879 6 13 4 3 4 [8200, 4097, 2050, 56, 7] :=
  @splitRule 26 67106879 6 12 4 3 4 [8200, 4097, 2050, 56, 7] 8196 (by decide +kernel) c1301 (expand (k' := 4) (z' := 3) (w' := 4) c1303 (by decide) (by decide) (by decide))

theorem c1305 : goal 26 67106879 6 14 4 3 4 [4097, 2050, 56, 7] :=
  @splitRule 26 67106879 6 13 4 3 4 [4097, 2050, 56, 7] 8200 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c1300 (by decide) (by decide) (by decide)) c1304

theorem c1306 : goal 26 67106879 6 15 4 3 4 [2050, 56, 7] :=
  @splitRule 26 67106879 6 14 4 3 4 [2050, 56, 7] 4097 (by decide +kernel) c1299 c1305

theorem c1307 : goal 26 67106943 7 15 4 3 4 [64, 2050, 65, 56, 7] :=
  @pinRule 26 67106943 6 15 4 3 4 [64, 2050, 65, 56, 7] 6 rfl c1306

theorem c1308 : goal 26 67106943 7 16 5 4 4 [2050, 65, 56, 7] :=
  @splitRule 26 67106943 7 15 5 4 4 [2050, 65, 56, 7] 64 (by decide +kernel) c1297 (expand (k' := 5) (z' := 4) (w' := 4) c1307 (by decide) (by decide) (by decide))

theorem c1309 : goal 26 67106943 7 17 5 4 4 [65, 56, 7] :=
  @splitRule 26 67106943 7 16 5 4 4 [65, 56, 7] 2050 (by decide +kernel) c1288 c1308

theorem c1310 : goal 26 67107967 8 18 5 4 4 [3072, 65, 56, 7] :=
  @pairRule 26 67107967 7 17 5 4 4 [3072, 65, 56, 7] 10 11 (by decide) rfl c1309

theorem c1311 : goal 26 67107967 8 19 5 4 4 [65, 56, 7] :=
  @splitRule 26 67107967 8 18 5 4 4 [65, 56, 7] 3072 (by decide +kernel) c1282 c1310

theorem c1312 : goal 26 66978759 7 13 3 2 4 [64, 896, 65, 7] :=
  @pinRule 26 66978759 6 13 3 2 4 [64, 896, 65, 7] 6 rfl c78

theorem c1313 : goal 26 66978759 7 14 3 2 4 [896, 65, 7] :=
  @splitRule 26 66978759 7 13 3 2 4 [896, 65, 7] 64 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p794 (by decide) (by decide) (by decide)) c1312

theorem c1314 : goal 26 67044295 6 11 3 3 4 [131584, 65538, 896, 65, 7] :=
  @splitRule 26 67044295 6 10 3 3 4 [131584, 65538, 896, 65, 7] 132 (by decide +kernel) p797 (expand (k' := 3) (z' := 3) (w' := 4) p798 (by decide) (by decide) (by decide))

theorem c1315 : goal 26 67044295 6 12 3 3 4 [65538, 896, 65, 7] :=
  @splitRule 26 67044295 6 11 3 3 4 [65538, 896, 65, 7] 131584 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p796 (by decide) (by decide) (by decide)) c1314

theorem c1316 : goal 26 67044295 6 13 3 3 4 [896, 65, 7] :=
  @splitRule 26 67044295 6 12 3 3 4 [896, 65, 7] 65538 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p795 (by decide) (by decide) (by decide)) c1315

theorem c1317 : goal 26 67077063 7 14 3 3 4 [98304, 896, 65, 7] :=
  @pairRule 26 67077063 6 13 3 3 4 [98304, 896, 65, 7] 15 16 (by decide) rfl c1316

theorem c1318 : goal 26 67077063 7 15 3 3 4 [896, 65, 7] :=
  @splitRule 26 67077063 7 14 3 3 4 [896, 65, 7] 98304 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c1313 (by decide) (by decide) (by decide)) c1317

theorem c1319 : goal 26 67044293 5 11 5 4 4 [896, 65, 7] :=
  @splitRule 26 67044293 5 10 5 4 4 [896, 65, 7] 68 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p799 (by decide) (by decide) (by decide)) p800

theorem c1320 : goal 26 67077061 6 12 5 4 4 [98304, 896, 65, 7] :=
  @pairRule 26 67077061 5 11 5 4 4 [98304, 896, 65, 7] 15 16 (by decide) rfl c1319

theorem c1321 : goal 26 67077061 6 13 5 4 4 [896, 65, 7] :=
  @splitRule 26 67077061 6 12 5 4 4 [896, 65, 7] 98304 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p795 (by decide) (by decide) (by decide)) c1320

theorem c1322 : goal 26 67093447 6 13 4 3 4 [16386, 896, 65, 7] :=
  @splitRule 26 67093447 6 12 4 3 4 [16386, 896, 65, 7] 64 (by decide +kernel) p801 p802

theorem c1323 : goal 26 67093447 6 14 5 4 4 [896, 65, 7] :=
  @splitRule 26 67093447 6 13 5 4 4 [896, 65, 7] 16386 (by decide +kernel) c1321 (expand (k' := 5) (z' := 4) (w' := 4) c1322 (by decide) (by decide) (by decide))

theorem c1324 : goal 26 67093479 7 15 5 4 4 [16416, 896, 65, 7] :=
  @pairRule 26 67093479 6 14 5 4 4 [16416, 896, 65, 7] 5 14 (by decide) rfl c1323

theorem c1325 : goal 26 67093479 7 16 5 4 4 [896, 65, 7] :=
  @splitRule 26 67093479 7 15 5 4 4 [896, 65, 7] 16416 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1318 (by decide) (by decide) (by decide)) c1324

theorem c1326 : goal 26 67093495 8 17 5 4 4 [896, 65, 56, 7] :=
  @pairRule 26 67093495 7 16 5 4 4 [896, 65, 56, 7] 4 5 (by decide) rfl c1325

theorem c1327 : goal 26 67052456 5 11 5 4 4 [8200, 896, 56] :=
  @splitRule 26 67052456 5 10 5 4 4 [8200, 896, 56] 8224 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p805 (by decide) (by decide) (by decide)) p806

theorem c1328 : goal 26 67085224 6 12 5 4 4 [98304, 8200, 896, 56] :=
  @pairRule 26 67085224 5 11 5 4 4 [98304, 8200, 896, 56] 15 16 (by decide) rfl c1327

theorem c1329 : goal 26 67085224 6 13 5 4 4 [8200, 896, 56] :=
  @splitRule 26 67085224 6 12 5 4 4 [8200, 896, 56] 98304 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p804 (by decide) (by decide) (by decide)) c1328

theorem c1330 : goal 26 67085288 7 14 5 4 4 [32832, 8200, 896, 56] :=
  @pairRule 26 67085288 6 13 5 4 4 [32832, 8200, 896, 56] 6 15 (by decide) rfl c1329

theorem c1331 : goal 26 67085288 7 15 5 4 4 [8200, 896, 56] :=
  @splitRule 26 67085288 7 14 5 4 4 [8200, 896, 56] 32832 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p803 (by decide) (by decide) (by decide)) c1330

theorem c1332 : goal 26 67085289 8 15 5 4 4 [8200, 896, 65, 56, 7] :=
  @pinRule 26 67085289 7 15 5 4 4 [8200, 896, 65, 56, 7] 0 rfl c1331

theorem c1333 : goal 26 67068269 7 10 3 3 4 [139264, 65792, 288, 16388, 8200, 65, 56, 7] :=
  @splitRule 26 67068269 7 9 3 3 4 [139264, 65792, 288, 16388, 8200, 65, 56, 7] 327680 (by decide +kernel) p810 (expand (k' := 3) (z' := 3) (w' := 4) p811 (by decide) (by decide) (by decide))

theorem c1334 : goal 26 67068269 7 11 3 3 4 [65792, 288, 16388, 8200, 65, 56, 7] :=
  @splitRule 26 67068269 7 10 3 3 4 [65792, 288, 16388, 8200, 65, 56, 7] 139264 (by decide +kernel) p809 c1333

theorem c1335 : goal 26 67068269 7 12 3 3 4 [288, 16388, 8200, 65, 56, 7] :=
  @splitRule 26 67068269 7 11 3 3 4 [288, 16388, 8200, 65, 56, 7] 65792 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p808 (by decide) (by decide) (by decide)) c1334

theorem c1336 : goal 26 67068269 7 13 3 3 4 [16388, 8200, 65, 56, 7] :=
  @splitRule 26 67068269 7 12 3 3 4 [16388, 8200, 65, 56, 7] 288 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p807 (by decide) (by decide) (by decide)) c1335

theorem c1337 : goal 26 67068397 8 14 3 3 4 [16388, 8200, 896, 65, 56, 7] :=
  @pairRule 26 67068397 7 13 3 3 4 [16388, 8200, 896, 65, 56, 7] 7 8 (by decide) rfl c1336

theorem c1338 : goal 26 67101509 7 10 3 3 4 [147456, 65600, 8448, 33280, 16388, 896, 65, 7] :=
  @splitRule 26 67101509 7 9 3 3 4 [147456, 65600, 8448, 33280, 16388, 896, 65, 7] 327680 (by decide +kernel) p815 (expand (k' := 3) (z' := 3) (w' := 4) p816 (by decide) (by decide) (by decide))

theorem c1339 : goal 26 67101509 7 11 3 3 4 [65600, 8448, 33280, 16388, 896, 65, 7] :=
  @splitRule 26 67101509 7 10 3 3 4 [65600, 8448, 33280, 16388, 896, 65, 7] 147456 (by decide +kernel) p814 c1338

theorem c1340 : goal 26 67101509 7 12 3 3 4 [8448, 33280, 16388, 896, 65, 7] :=
  @splitRule 26 67101509 7 11 3 3 4 [8448, 33280, 16388, 896, 65, 7] 65600 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p813 (by decide) (by decide) (by decide)) c1339

theorem c1341 : goal 26 67101509 7 13 3 3 4 [33280, 16388, 896, 65, 7] :=
  @splitRule 26 67101509 7 12 3 3 4 [33280, 16388, 896, 65, 7] 8448 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p812 (by decide) (by decide) (by decide)) c1340

theorem c1342 : goal 26 67101517 8 13 3 3 4 [33280, 16388, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67101517 7 13 3 3 4 [33280, 16388, 8200, 896, 65, 56, 7] 3 rfl c1341

theorem c1343 : goal 26 67027941 7 10 3 3 4 [131328, 917504, 160, 33280, 16388, 896, 65, 7] :=
  @splitRule 26 67027941 7 9 3 3 4 [131328, 917504, 160, 33280, 16388, 896, 65, 7] 262400 (by decide +kernel) p819 (expand (k' := 3) (z' := 3) (w' := 4) p820 (by decide) (by decide) (by decide))

theorem c1344 : goal 26 67027941 7 11 3 3 4 [917504, 160, 33280, 16388, 896, 65, 7] :=
  @splitRule 26 67027941 7 10 3 3 4 [917504, 160, 33280, 16388, 896, 65, 7] 131328 (by decide +kernel) p818 c1343

theorem c1345 : goal 26 67027941 7 12 4 4 4 [160, 33280, 16388, 896, 65, 7] :=
  @splitRule 26 67027941 7 11 4 4 4 [160, 33280, 16388, 896, 65, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p817 (by decide) (by decide) (by decide)) c1344

theorem c1346 : goal 26 67027949 8 12 4 4 4 [160, 33280, 16388, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67027949 7 12 4 4 4 [160, 33280, 16388, 8200, 896, 65, 56, 7] 3 rfl c1345

theorem c1347 : goal 26 67068141 7 10 3 3 4 [131200, 73728, 160, 16388, 8200, 65, 56, 7] :=
  @splitRule 26 67068141 7 9 3 3 4 [131200, 73728, 160, 16388, 8200, 65, 56, 7] 327680 (by decide +kernel) p822 (expand (k' := 3) (z' := 3) (w' := 4) p823 (by decide) (by decide) (by decide))

theorem c1348 : goal 26 67068141 7 11 3 3 4 [73728, 160, 16388, 8200, 65, 56, 7] :=
  @splitRule 26 67068141 7 10 3 3 4 [73728, 160, 16388, 8200, 65, 56, 7] 131200 (by decide +kernel) p821 c1347

theorem c1349 : goal 26 67068653 8 11 3 3 4 [73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67068653 7 11 3 3 4 [73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] 9 rfl c1348

theorem c1350 : goal 26 66937325 7 10 3 3 4 [73728, 160, 16388, 8200, 896, 65, 56, 7] :=
  @splitRule 26 66937325 7 9 3 3 4 [73728, 160, 16388, 8200, 896, 65, 56, 7] 262400 (by decide +kernel) p824 (expand (k' := 3) (z' := 3) (w' := 4) p825 (by decide) (by decide) (by decide))

theorem c1351 : goal 26 66970093 8 10 3 3 4 [33024, 73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] :=
  @pinRule 26 66970093 7 10 3 3 4 [33024, 73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] 15 rfl c1350

theorem c1352 : goal 26 67068653 7 9 4 3 4 [131584, 73728, 160, 16388, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67068653 7 8 4 3 4 [131584, 73728, 160, 16388, 8200, 896, 65, 56, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p826 (by decide) (by decide) (by decide)) p827

theorem c1353 : goal 26 67101421 8 9 4 3 4 [131584, 33024, 73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67101421 7 9 4 3 4 [131584, 33024, 73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] 15 rfl c1352

theorem c1354 : goal 26 67101421 7 9 4 3 4 [131584, 73728, 160, 33280, 16388, 8200, 65, 56, 7] :=
  @splitRule 26 67101421 7 8 4 3 4 [131584, 73728, 160, 33280, 16388, 8200, 65, 56, 7] 32776 (by decide +kernel) p828 (expand (k' := 4) (z' := 3) (w' := 4) p829 (by decide) (by decide) (by decide))

theorem c1355 : goal 26 67101677 8 9 4 3 4 [256, 131584, 33024, 73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67101677 7 9 4 3 4 [256, 131584, 33024, 73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] 8 rfl c1354

theorem c1356 : goal 26 67101677 8 10 4 3 4 [131584, 33024, 73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101677 8 9 4 3 4 [131584, 33024, 73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] 256 (by decide +kernel) c1353 c1355

theorem c1357 : goal 26 67101677 8 11 4 3 4 [33024, 73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101677 8 10 4 3 4 [33024, 73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] 131584 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c1351 (by decide) (by decide) (by decide)) c1356

theorem c1358 : goal 26 67101677 8 12 4 3 4 [73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101677 8 11 4 3 4 [73728, 160, 33280, 16388, 8200, 896, 65, 56, 7] 33024 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c1349 (by decide) (by decide) (by decide)) c1357

theorem c1359 : goal 26 67101677 8 13 4 4 4 [160, 33280, 16388, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101677 8 12 4 4 4 [160, 33280, 16388, 8200, 896, 65, 56, 7] 73728 (by decide +kernel) c1346 (expand (k' := 4) (z' := 4) (w' := 4) c1358 (by decide) (by decide) (by decide))

theorem c1360 : goal 26 67101677 8 14 4 4 4 [33280, 16388, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101677 8 13 4 4 4 [33280, 16388, 8200, 896, 65, 56, 7] 160 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1342 (by decide) (by decide) (by decide)) c1359

theorem c1361 : goal 26 67101677 8 15 4 4 4 [16388, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101677 8 14 4 4 4 [16388, 8200, 896, 65, 56, 7] 33280 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1337 (by decide) (by decide) (by decide)) c1360

theorem c1362 : goal 26 67101677 8 16 5 4 4 [8200, 896, 65, 56, 7] :=
  @splitRule 26 67101677 8 15 5 4 4 [8200, 896, 65, 56, 7] 16388 (by decide +kernel) c1332 (expand (k' := 5) (z' := 4) (w' := 4) c1361 (by decide) (by decide) (by decide))

theorem c1363 : goal 26 66855039 6 11 3 3 4 [18, 8200, 65, 56, 7] :=
  @splitRule 26 66855039 6 10 3 3 4 [18, 8200, 65, 56, 7] 64 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p831 (by decide) (by decide) (by decide)) p832

theorem c1364 : goal 26 66986111 7 12 3 3 4 [393216, 18, 8200, 65, 56, 7] :=
  @pairRule 26 66986111 6 11 3 3 4 [393216, 18, 8200, 65, 56, 7] 17 18 (by decide) rfl c1363

theorem c1365 : goal 26 66986111 7 13 3 3 4 [18, 8200, 65, 56, 7] :=
  @splitRule 26 66986111 7 12 3 3 4 [18, 8200, 65, 56, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p830 (by decide) (by decide) (by decide)) c1364

theorem c1366 : goal 26 66920575 6 9 3 2 4 [65540, 851968, 18, 8200, 65, 56, 7] :=
  @splitRule 26 66920575 6 8 3 2 4 [65540, 851968, 18, 8200, 65, 56, 7] 8224 (by decide +kernel) p835 (expand (k' := 3) (z' := 2) (w' := 4) p836 (by decide) (by decide) (by decide))

theorem c1367 : goal 26 66920575 6 10 3 2 4 [851968, 18, 8200, 65, 56, 7] :=
  @splitRule 26 66920575 6 9 3 2 4 [851968, 18, 8200, 65, 56, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p834 (by decide) (by decide) (by decide)) c1366

theorem c1368 : goal 26 66920575 6 11 4 3 4 [18, 8200, 65, 56, 7] :=
  @splitRule 26 66920575 6 10 4 3 4 [18, 8200, 65, 56, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p833 (by decide) (by decide) (by decide)) c1367

theorem c1369 : goal 26 66953343 7 12 4 3 4 [98560, 18, 8200, 65, 56, 7] :=
  @pairRule 26 66953343 6 11 4 3 4 [98560, 18, 8200, 65, 56, 7] 15 16 (by decide) rfl c1368

theorem c1370 : goal 26 66986111 6 9 3 2 4 [131076, 917504, 18, 8200, 65, 56, 7] :=
  @splitRule 26 66986111 6 8 3 2 4 [131076, 917504, 18, 8200, 65, 56, 7] 8224 (by decide +kernel) p838 (expand (k' := 3) (z' := 2) (w' := 4) p839 (by decide) (by decide) (by decide))

theorem c1371 : goal 26 66986111 6 10 3 2 4 [917504, 18, 8200, 65, 56, 7] :=
  @splitRule 26 66986111 6 9 3 2 4 [917504, 18, 8200, 65, 56, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p837 (by decide) (by decide) (by decide)) c1370

theorem c1372 : goal 26 66986111 6 11 4 3 4 [18, 8200, 65, 56, 7] :=
  @splitRule 26 66986111 6 10 4 3 4 [18, 8200, 65, 56, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p833 (by decide) (by decide) (by decide)) c1371

theorem c1373 : goal 26 66986367 7 11 4 3 4 [131328, 98560, 18, 8200, 65, 56, 7] :=
  @pinRule 26 66986367 6 11 4 3 4 [131328, 98560, 18, 8200, 65, 56, 7] 8 rfl c1372

theorem c1374 : goal 26 67051647 5 9 4 3 4 [18, 8200, 65, 56, 7] :=
  @splitRule 26 67051647 5 8 4 3 4 [18, 8200, 65, 56, 7] 96 (by decide +kernel) p840 (expand (k' := 4) (z' := 3) (w' := 4) p841 (by decide) (by decide) (by decide))

theorem c1375 : goal 26 67051903 6 10 4 3 4 [131328, 18, 8200, 65, 56, 7] :=
  @pairRule 26 67051903 5 9 4 3 4 [131328, 18, 8200, 65, 56, 7] 8 17 (by decide) rfl c1374

theorem c1376 : goal 26 67084671 7 11 4 3 4 [98304, 131328, 98560, 18, 8200, 65, 56, 7] :=
  @pairRule 26 67084671 6 10 4 3 4 [98304, 131328, 98560, 18, 8200, 65, 56, 7] 15 16 (by decide) rfl c1375

theorem c1377 : goal 26 67084671 7 12 4 3 4 [131328, 98560, 18, 8200, 65, 56, 7] :=
  @splitRule 26 67084671 7 11 4 3 4 [131328, 98560, 18, 8200, 65, 56, 7] 98304 (by decide +kernel) c1373 c1376

theorem c1378 : goal 26 67084671 7 13 4 3 4 [98560, 18, 8200, 65, 56, 7] :=
  @splitRule 26 67084671 7 12 4 3 4 [98560, 18, 8200, 65, 56, 7] 131328 (by decide +kernel) c1369 c1377

theorem c1379 : goal 26 67084671 7 14 5 4 4 [18, 8200, 65, 56, 7] :=
  @splitRule 26 67084671 7 13 5 4 4 [18, 8200, 65, 56, 7] 98560 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1365 (by decide) (by decide) (by decide)) c1378

theorem c1380 : goal 26 67084799 8 15 5 4 4 [18, 8200, 896, 65, 56, 7] :=
  @pairRule 26 67084799 7 14 5 4 4 [18, 8200, 896, 65, 56, 7] 7 8 (by decide) rfl c1379

theorem c1381 : goal 26 66920831 7 12 4 3 4 [65920, 18, 8200, 65, 56, 7] :=
  @pairRule 26 66920831 6 11 4 3 4 [65920, 18, 8200, 65, 56, 7] 8 16 (by decide) rfl c1368

theorem c1382 : goal 26 66986239 7 11 4 3 4 [131200, 65920, 18, 8200, 65, 56, 7] :=
  @pinRule 26 66986239 6 11 4 3 4 [131200, 65920, 18, 8200, 65, 56, 7] 7 rfl c1372

theorem c1383 : goal 26 67051775 6 10 4 3 4 [131200, 18, 8200, 65, 56, 7] :=
  @pairRule 26 67051775 5 9 4 3 4 [131200, 18, 8200, 65, 56, 7] 7 17 (by decide) rfl c1374

theorem c1384 : goal 26 67052031 7 11 4 3 4 [65792, 131200, 65920, 18, 8200, 65, 56, 7] :=
  @pairRule 26 67052031 6 10 4 3 4 [65792, 131200, 65920, 18, 8200, 65, 56, 7] 8 16 (by decide) rfl c1383

theorem c1385 : goal 26 67052031 7 12 4 3 4 [131200, 65920, 18, 8200, 65, 56, 7] :=
  @splitRule 26 67052031 7 11 4 3 4 [131200, 65920, 18, 8200, 65, 56, 7] 65792 (by decide +kernel) c1382 c1384

theorem c1386 : goal 26 67052031 7 13 4 3 4 [65920, 18, 8200, 65, 56, 7] :=
  @splitRule 26 67052031 7 12 4 3 4 [65920, 18, 8200, 65, 56, 7] 131200 (by decide +kernel) c1381 c1385

theorem c1387 : goal 26 67052031 7 14 5 4 4 [18, 8200, 65, 56, 7] :=
  @splitRule 26 67052031 7 13 5 4 4 [18, 8200, 65, 56, 7] 65920 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1365 (by decide) (by decide) (by decide)) c1386

theorem c1388 : goal 26 67052543 8 14 5 4 4 [16896, 18, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67052543 7 14 5 4 4 [16896, 18, 8200, 896, 65, 56, 7] 9 rfl c1387

theorem c1389 : goal 26 67035962 7 10 3 3 4 [131104, 917504, 49152, 16896, 18, 8200, 896, 56] :=
  @splitRule 26 67035962 7 9 3 3 4 [131104, 917504, 49152, 16896, 18, 8200, 896, 56] 262176 (by decide +kernel) p844 (expand (k' := 3) (z' := 3) (w' := 4) p845 (by decide) (by decide) (by decide))

theorem c1390 : goal 26 67035962 7 11 3 3 4 [917504, 49152, 16896, 18, 8200, 896, 56] :=
  @splitRule 26 67035962 7 10 3 3 4 [917504, 49152, 16896, 18, 8200, 896, 56] 131104 (by decide +kernel) p843 c1389

theorem c1391 : goal 26 67035962 7 12 4 4 4 [49152, 16896, 18, 8200, 896, 56] :=
  @splitRule 26 67035962 7 11 4 4 4 [49152, 16896, 18, 8200, 896, 56] 917504 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p842 (by decide) (by decide) (by decide)) c1390

theorem c1392 : goal 26 67035963 8 12 4 4 4 [49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67035963 7 12 4 4 4 [49152, 16896, 18, 8200, 896, 65, 56, 7] 0 rfl c1391

theorem c1393 : goal 26 67093331 7 10 3 3 4 [131088, 65600, 49152, 16896, 18, 896, 65, 7] :=
  @splitRule 26 67093331 7 9 3 3 4 [131088, 65600, 49152, 16896, 18, 896, 65, 7] 327680 (by decide +kernel) p847 (expand (k' := 3) (z' := 3) (w' := 4) p848 (by decide) (by decide) (by decide))

theorem c1394 : goal 26 67093331 7 11 3 3 4 [65600, 49152, 16896, 18, 896, 65, 7] :=
  @splitRule 26 67093331 7 10 3 3 4 [65600, 49152, 16896, 18, 896, 65, 7] 131088 (by decide +kernel) p846 c1393

theorem c1395 : goal 26 67093339 8 11 3 3 4 [65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67093339 7 11 3 3 4 [65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] 3 rfl c1394

theorem c1396 : goal 26 66962291 7 10 3 3 4 [65600, 49152, 16896, 18, 896, 65, 56, 7] :=
  @splitRule 26 66962291 7 9 3 3 4 [65600, 49152, 16896, 18, 896, 65, 56, 7] 262176 (by decide +kernel) p849 (expand (k' := 3) (z' := 3) (w' := 4) p850 (by decide) (by decide) (by decide))

theorem c1397 : goal 26 66970483 8 10 3 3 4 [8224, 65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @pinRule 26 66970483 7 10 3 3 4 [8224, 65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] 13 rfl c1396

theorem c1398 : goal 26 67093339 7 9 4 3 4 [131080, 65600, 49152, 16896, 18, 896, 65, 56, 7] :=
  @splitRule 26 67093339 7 8 4 3 4 [131080, 65600, 49152, 16896, 18, 896, 65, 56, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p851 (by decide) (by decide) (by decide)) p852

theorem c1399 : goal 26 67101531 8 9 4 3 4 [131080, 8224, 65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67101531 7 9 4 3 4 [131080, 8224, 65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] 13 rfl c1398

theorem c1400 : goal 26 67101531 7 9 4 3 4 [131080, 65600, 49152, 16896, 18, 8200, 896, 65, 7] :=
  @splitRule 26 67101531 7 8 4 3 4 [131080, 65600, 49152, 16896, 18, 8200, 896, 65, 7] 8193 (by decide +kernel) p853 (expand (k' := 4) (z' := 3) (w' := 4) p854 (by decide) (by decide) (by decide))

theorem c1401 : goal 26 67101563 8 9 4 3 4 [32, 131080, 8224, 65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67101563 7 9 4 3 4 [32, 131080, 8224, 65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] 5 rfl c1400

theorem c1402 : goal 26 67101563 8 10 4 3 4 [131080, 8224, 65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101563 8 9 4 3 4 [131080, 8224, 65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] 32 (by decide +kernel) c1399 c1401

theorem c1403 : goal 26 67101563 8 11 4 3 4 [8224, 65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101563 8 10 4 3 4 [8224, 65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] 131080 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c1397 (by decide) (by decide) (by decide)) c1402

theorem c1404 : goal 26 67101563 8 12 4 3 4 [65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101563 8 11 4 3 4 [65600, 49152, 16896, 18, 8200, 896, 65, 56, 7] 8224 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c1395 (by decide) (by decide) (by decide)) c1403

theorem c1405 : goal 26 67101563 8 13 4 4 4 [49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101563 8 12 4 4 4 [49152, 16896, 18, 8200, 896, 65, 56, 7] 65600 (by decide +kernel) c1392 (expand (k' := 4) (z' := 4) (w' := 4) c1404 (by decide) (by decide) (by decide))

theorem c1406 : goal 26 67051615 6 10 2 2 4 [73728, 18, 8200, 65, 56, 7] :=
  @splitRule 26 67051615 6 9 2 2 4 [73728, 18, 8200, 65, 56, 7] 196608 (by decide +kernel) p856 p857

theorem c1407 : goal 26 67051615 6 11 2 2 4 [18, 8200, 65, 56, 7] :=
  @splitRule 26 67051615 6 10 2 2 4 [18, 8200, 65, 56, 7] 73728 (by decide +kernel) p855 c1406

theorem c1408 : goal 26 67051743 7 11 2 2 4 [132, 18, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67051743 6 11 2 2 4 [132, 18, 8200, 896, 65, 56, 7] 7 rfl c1407

theorem c1409 : goal 26 67052287 7 11 4 3 4 [544, 132, 18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67052287 7 10 4 3 4 [544, 132, 18, 8200, 896, 65, 56, 7] 4 (by decide +kernel) p858 (expand (k' := 4) (z' := 3) (w' := 4) p859 (by decide) (by decide) (by decide))

theorem c1410 : goal 26 67052287 7 12 4 3 4 [132, 18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67052287 7 11 4 3 4 [132, 18, 8200, 896, 65, 56, 7] 544 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c1408 (by decide) (by decide) (by decide)) c1409

theorem c1411 : goal 26 67068671 8 12 4 3 4 [132, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67068671 7 12 4 3 4 [132, 49152, 16896, 18, 8200, 896, 65, 56, 7] 14 rfl c1410

theorem c1412 : goal 26 67084773 5 9 4 3 4 [33024, 132, 896, 65, 7] :=
  @splitRule 26 67084773 5 8 4 3 4 [33024, 132, 896, 65, 7] 204832 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p860 (by decide) (by decide) (by decide)) p861

theorem c1413 : goal 26 67101157 6 9 4 3 4 [33024, 132, 49152, 16896, 896, 65, 7] :=
  @pinRule 26 67101157 5 9 4 3 4 [33024, 132, 49152, 16896, 896, 65, 7] 14 rfl c1412

theorem c1414 : goal 26 67101669 6 10 4 3 4 [33024, 132, 49152, 16896, 896, 65, 7] :=
  @splitRule 26 67101669 6 9 4 3 4 [33024, 132, 49152, 16896, 896, 65, 7] 512 (by decide +kernel) c1413 p862

theorem c1415 : goal 26 67101677 7 11 4 3 4 [33024, 132, 49152, 16896, 8200, 896, 65, 7] :=
  @pairRule 26 67101677 6 10 4 3 4 [33024, 132, 49152, 16896, 8200, 896, 65, 7] 3 13 (by decide) rfl c1414

theorem c1416 : goal 26 67101693 8 11 4 3 4 [33024, 132, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67101693 7 11 4 3 4 [33024, 132, 49152, 16896, 18, 8200, 896, 65, 56, 7] 4 rfl c1415

theorem c1417 : goal 26 67101692 6 9 5 3 4 [68, 33024, 132, 49152, 16896, 8200, 896, 56] :=
  @splitRule 26 67101692 6 8 5 3 4 [68, 33024, 132, 49152, 16896, 8200, 896, 56] 512 (by decide +kernel) p864 p865

theorem c1418 : goal 26 67101692 6 10 5 3 4 [33024, 132, 49152, 16896, 8200, 896, 56] :=
  @splitRule 26 67101692 6 9 5 3 4 [33024, 132, 49152, 16896, 8200, 896, 56] 68 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p863 (by decide) (by decide) (by decide)) c1417

theorem c1419 : goal 26 67101693 7 11 5 3 4 [33024, 132, 49152, 16896, 8200, 896, 65, 56] :=
  @pairRule 26 67101693 6 10 5 3 4 [33024, 132, 49152, 16896, 8200, 896, 65, 56] 0 6 (by decide) rfl c1418

theorem c1420 : goal 26 67101695 8 11 5 3 4 [2, 33024, 132, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @pinRule 26 67101695 7 11 5 3 4 [2, 33024, 132, 49152, 16896, 18, 8200, 896, 65, 56, 7] 1 rfl c1419

theorem c1421 : goal 26 67101695 8 12 5 3 4 [33024, 132, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101695 8 11 5 3 4 [33024, 132, 49152, 16896, 18, 8200, 896, 65, 56, 7] 2 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c1416 (by decide) (by decide) (by decide)) c1420

theorem c1422 : goal 26 67101695 8 13 5 3 4 [132, 49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101695 8 12 5 3 4 [132, 49152, 16896, 18, 8200, 896, 65, 56, 7] 33024 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c1411 (by decide) (by decide) (by decide)) c1421

theorem c1423 : goal 26 67101695 8 14 5 4 4 [49152, 16896, 18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101695 8 13 5 4 4 [49152, 16896, 18, 8200, 896, 65, 56, 7] 132 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1405 (by decide) (by decide) (by decide)) (expand (k' := 5) (z' := 4) (w' := 4) c1422 (by decide) (by decide) (by decide))

theorem c1424 : goal 26 67101695 8 15 5 4 4 [16896, 18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101695 8 14 5 4 4 [16896, 18, 8200, 896, 65, 56, 7] 49152 (by decide +kernel) c1388 c1423

theorem c1425 : goal 26 67101695 8 16 5 4 4 [18, 8200, 896, 65, 56, 7] :=
  @splitRule 26 67101695 8 15 5 4 4 [18, 8200, 896, 65, 56, 7] 16896 (by decide +kernel) c1380 c1424

theorem c1426 : goal 26 67101695 8 17 5 4 4 [8200, 896, 65, 56, 7] :=
  @splitRule 26 67101695 8 16 5 4 4 [8200, 896, 65, 56, 7] 18 (by decide +kernel) c1362 c1425

theorem c1427 : goal 26 67101695 8 18 5 4 4 [896, 65, 56, 7] :=
  @splitRule 26 67101695 8 17 5 4 4 [896, 65, 56, 7] 8200 (by decide +kernel) c1326 c1426

theorem c1428 : goal 26 66985287 6 10 3 2 4 [1028, 135168, 258, 7168, 65, 7] :=
  @splitRule 26 66985287 6 9 3 2 4 [1028, 135168, 258, 7168, 65, 7] 256 (by decide +kernel) p869 (expand (k' := 3) (z' := 2) (w' := 4) p870 (by decide) (by decide) (by decide))

theorem c1429 : goal 26 66985287 6 11 3 3 4 [135168, 258, 7168, 65, 7] :=
  @splitRule 26 66985287 6 10 3 3 4 [135168, 258, 7168, 65, 7] 1028 (by decide +kernel) p868 (expand (k' := 3) (z' := 3) (w' := 4) c1428 (by decide) (by decide) (by decide))

theorem c1430 : goal 26 66985287 6 12 3 3 4 [258, 7168, 65, 7] :=
  @splitRule 26 66985287 6 11 3 3 4 [258, 7168, 65, 7] 135168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p867 (by decide) (by decide) (by decide)) c1429

theorem c1431 : goal 26 66985287 6 13 3 3 4 [7168, 65, 7] :=
  @splitRule 26 66985287 6 12 3 3 4 [7168, 65, 7] 258 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p866 (by decide) (by decide) (by decide)) c1430

theorem c1432 : goal 26 66985415 7 14 3 3 4 [7168, 896, 65, 7] :=
  @pairRule 26 66985415 6 13 3 3 4 [7168, 896, 65, 7] 7 8 (by decide) rfl c1431

theorem c1433 : goal 26 66985829 7 9 2 1 4 [524352, 1056, 266240, 131076, 544, 7168, 896, 65, 7] :=
  @splitRule 26 66985829 7 8 2 1 4 [524352, 1056, 266240, 131076, 544, 7168, 896, 65, 7] 2304 (by decide +kernel) p875 p876

theorem c1434 : goal 26 66985829 7 10 2 2 4 [1056, 266240, 131076, 544, 7168, 896, 65, 7] :=
  @splitRule 26 66985829 7 9 2 2 4 [1056, 266240, 131076, 544, 7168, 896, 65, 7] 524352 (by decide +kernel) p874 (expand (k' := 2) (z' := 2) (w' := 4) c1433 (by decide) (by decide) (by decide))

theorem c1435 : goal 26 66985829 7 11 3 3 4 [266240, 131076, 544, 7168, 896, 65, 7] :=
  @splitRule 26 66985829 7 10 3 3 4 [266240, 131076, 544, 7168, 896, 65, 7] 1056 (by decide +kernel) p873 (expand (k' := 3) (z' := 3) (w' := 4) c1434 (by decide) (by decide) (by decide))

theorem c1436 : goal 26 66985829 7 12 3 3 4 [131076, 544, 7168, 896, 65, 7] :=
  @splitRule 26 66985829 7 11 3 3 4 [131076, 544, 7168, 896, 65, 7] 266240 (by decide +kernel) p872 c1435

theorem c1437 : goal 26 66985829 7 13 3 3 4 [544, 7168, 896, 65, 7] :=
  @splitRule 26 66985829 7 12 3 3 4 [544, 7168, 896, 65, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p871 (by decide) (by decide) (by decide)) c1436

theorem c1438 : goal 26 66849767 6 9 3 2 4 [2052, 788480, 130, 544, 896, 65, 7] :=
  @splitRule 26 66849767 6 8 3 2 4 [2052, 788480, 130, 544, 896, 65, 7] 288 (by decide +kernel) p879 (expand (k' := 3) (z' := 2) (w' := 4) p880 (by decide) (by decide) (by decide))

theorem c1439 : goal 26 66849767 6 10 3 2 4 [788480, 130, 544, 896, 65, 7] :=
  @splitRule 26 66849767 6 9 3 2 4 [788480, 130, 544, 896, 65, 7] 2052 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p878 (by decide) (by decide) (by decide)) c1438

theorem c1440 : goal 26 66849767 6 11 4 3 4 [130, 544, 896, 65, 7] :=
  @splitRule 26 66849767 6 10 4 3 4 [130, 544, 896, 65, 7] 788480 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p877 (by decide) (by decide) (by decide)) c1439

theorem c1441 : goal 26 66850791 7 12 4 3 4 [130, 544, 7168, 896, 65, 7] :=
  @pairRule 26 66850791 6 11 4 3 4 [130, 544, 7168, 896, 65, 7] 10 11 (by decide) rfl c1440

theorem c1442 : goal 26 66978791 6 9 3 2 4 [131076, 917504, 130, 544, 896, 65, 7] :=
  @splitRule 26 66978791 6 8 3 2 4 [131076, 917504, 130, 544, 896, 65, 7] 288 (by decide +kernel) p882 (expand (k' := 3) (z' := 2) (w' := 4) p883 (by decide) (by decide) (by decide))

theorem c1443 : goal 26 66978791 6 10 3 2 4 [917504, 130, 544, 896, 65, 7] :=
  @splitRule 26 66978791 6 9 3 2 4 [917504, 130, 544, 896, 65, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p881 (by decide) (by decide) (by decide)) c1442

theorem c1444 : goal 26 66978791 6 11 4 3 4 [130, 544, 896, 65, 7] :=
  @splitRule 26 66978791 6 10 4 3 4 [130, 544, 896, 65, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p877 (by decide) (by decide) (by decide)) c1443

theorem c1445 : goal 26 66982887 7 11 4 3 4 [135168, 130, 544, 7168, 896, 65, 7] :=
  @pinRule 26 66982887 6 11 4 3 4 [135168, 130, 544, 7168, 896, 65, 7] 12 rfl c1444

theorem c1446 : goal 26 66980839 5 9 4 3 4 [130, 544, 896, 65, 7] :=
  @splitRule 26 66980839 5 8 4 3 4 [130, 544, 896, 65, 7] 36 (by decide +kernel) p884 (expand (k' := 4) (z' := 3) (w' := 4) p885 (by decide) (by decide) (by decide))

theorem c1447 : goal 26 66984935 6 10 4 3 4 [135168, 130, 544, 896, 65, 7] :=
  @pairRule 26 66984935 5 9 4 3 4 [135168, 130, 544, 896, 65, 7] 12 17 (by decide) rfl c1446

theorem c1448 : goal 26 66985959 7 11 4 3 4 [3072, 135168, 130, 544, 7168, 896, 65, 7] :=
  @pairRule 26 66985959 6 10 4 3 4 [3072, 135168, 130, 544, 7168, 896, 65, 7] 10 11 (by decide) rfl c1447

theorem c1449 : goal 26 66985959 7 12 4 3 4 [135168, 130, 544, 7168, 896, 65, 7] :=
  @splitRule 26 66985959 7 11 4 3 4 [135168, 130, 544, 7168, 896, 65, 7] 3072 (by decide +kernel) c1445 c1448

theorem c1450 : goal 26 66985959 7 13 4 3 4 [130, 544, 7168, 896, 65, 7] :=
  @splitRule 26 66985959 7 12 4 3 4 [130, 544, 7168, 896, 65, 7] 135168 (by decide +kernel) c1441 c1449

theorem c1451 : goal 26 66985959 7 14 4 3 4 [544, 7168, 896, 65, 7] :=
  @splitRule 26 66985959 7 13 4 3 4 [544, 7168, 896, 65, 7] 130 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c1437 (by decide) (by decide) (by decide)) c1450

theorem c1452 : goal 26 66985959 7 15 4 3 4 [7168, 896, 65, 7] :=
  @splitRule 26 66985959 7 14 4 3 4 [7168, 896, 65, 7] 544 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c1432 (by decide) (by decide) (by decide)) c1451

theorem c1453 : goal 26 66985975 8 16 4 3 4 [7168, 896, 65, 56, 7] :=
  @pairRule 26 66985975 7 15 4 3 4 [7168, 896, 65, 56, 7] 4 5 (by decide) rfl c1452

theorem c1454 : goal 26 66919789 7 9 2 1 4 [524544, 1056, 266240, 260, 65544, 7168, 65, 56, 7] :=
  @splitRule 26 66919789 7 8 2 1 4 [524544, 1056, 266240, 260, 65544, 7168, 65, 56, 7] 67584 (by decide +kernel) p890 p891

theorem c1455 : goal 26 66919789 7 10 2 2 4 [1056, 266240, 260, 65544, 7168, 65, 56, 7] :=
  @splitRule 26 66919789 7 9 2 2 4 [1056, 266240, 260, 65544, 7168, 65, 56, 7] 524544 (by decide +kernel) p889 (expand (k' := 2) (z' := 2) (w' := 4) c1454 (by decide) (by decide) (by decide))

theorem c1456 : goal 26 66919789 7 11 3 3 4 [266240, 260, 65544, 7168, 65, 56, 7] :=
  @splitRule 26 66919789 7 10 3 3 4 [266240, 260, 65544, 7168, 65, 56, 7] 1056 (by decide +kernel) p888 (expand (k' := 3) (z' := 3) (w' := 4) c1455 (by decide) (by decide) (by decide))

theorem c1457 : goal 26 66919789 7 12 3 3 4 [260, 65544, 7168, 65, 56, 7] :=
  @splitRule 26 66919789 7 11 3 3 4 [260, 65544, 7168, 65, 56, 7] 266240 (by decide +kernel) p887 c1456

theorem c1458 : goal 26 66919789 7 13 3 3 4 [65544, 7168, 65, 56, 7] :=
  @splitRule 26 66919789 7 12 3 3 4 [65544, 7168, 65, 56, 7] 260 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p886 (by decide) (by decide) (by decide)) c1457

theorem c1459 : goal 26 66914431 6 9 3 2 4 [2052, 788480, 18, 65544, 65, 56, 7] :=
  @splitRule 26 66914431 6 8 3 2 4 [2052, 788480, 18, 65544, 65, 56, 7] 65568 (by decide +kernel) p894 (expand (k' := 3) (z' := 2) (w' := 4) p895 (by decide) (by decide) (by decide))

theorem c1460 : goal 26 66914431 6 10 3 2 4 [788480, 18, 65544, 65, 56, 7] :=
  @splitRule 26 66914431 6 9 3 2 4 [788480, 18, 65544, 65, 56, 7] 2052 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p893 (by decide) (by decide) (by decide)) c1459

theorem c1461 : goal 26 66914431 6 11 4 3 4 [18, 65544, 65, 56, 7] :=
  @splitRule 26 66914431 6 10 4 3 4 [18, 65544, 65, 56, 7] 788480 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p892 (by decide) (by decide) (by decide)) c1460

theorem c1462 : goal 26 66915455 7 12 4 3 4 [18, 65544, 7168, 65, 56, 7] :=
  @pairRule 26 66915455 6 11 4 3 4 [18, 65544, 7168, 65, 56, 7] 10 11 (by decide) rfl c1461

theorem c1463 : goal 26 66918527 7 11 4 3 4 [4352, 18, 65544, 7168, 65, 56, 7] :=
  @pinRule 26 66918527 6 11 4 3 4 [4352, 18, 65544, 7168, 65, 56, 7] 12 rfl c1461

theorem c1464 : goal 26 66919807 7 10 4 2 4 [96, 1280, 4352, 18, 65544, 7168, 65, 56, 7] :=
  @splitRule 26 66919807 7 9 4 2 4 [96, 1280, 4352, 18, 65544, 7168, 65, 56, 7] 4096 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p897 (by decide) (by decide) (by decide)) p898

theorem c1465 : goal 26 66919807 7 11 4 3 4 [1280, 4352, 18, 65544, 7168, 65, 56, 7] :=
  @splitRule 26 66919807 7 10 4 3 4 [1280, 4352, 18, 65544, 7168, 65, 56, 7] 96 (by decide +kernel) p896 (expand (k' := 4) (z' := 3) (w' := 4) c1464 (by decide) (by decide) (by decide))

theorem c1466 : goal 26 66919807 7 12 4 3 4 [4352, 18, 65544, 7168, 65, 56, 7] :=
  @splitRule 26 66919807 7 11 4 3 4 [4352, 18, 65544, 7168, 65, 56, 7] 1280 (by decide +kernel) c1463 c1465

theorem c1467 : goal 26 66919807 7 13 4 3 4 [18, 65544, 7168, 65, 56, 7] :=
  @splitRule 26 66919807 7 12 4 3 4 [18, 65544, 7168, 65, 56, 7] 4352 (by decide +kernel) c1462 c1466

theorem c1468 : goal 26 66919807 7 14 4 3 4 [65544, 7168, 65, 56, 7] :=
  @splitRule 26 66919807 7 13 4 3 4 [65544, 7168, 65, 56, 7] 18 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c1458 (by decide) (by decide) (by decide)) c1467

theorem c1469 : goal 26 66919935 8 15 4 3 4 [65544, 7168, 896, 65, 56, 7] :=
  @pairRule 26 66919935 7 14 4 3 4 [65544, 7168, 896, 65, 56, 7] 7 8 (by decide) rfl c1468

theorem c1470 : goal 26 66782142 6 9 2 2 4 [34, 524294, 144, 131584, 65544, 896, 56] :=
  @splitRule 26 66782142 6 8 2 2 4 [34, 524294, 144, 131584, 65544, 896, 56] 36 (by decide +kernel) p902 p903

theorem c1471 : goal 26 66782142 6 10 2 2 4 [524294, 144, 131584, 65544, 896, 56] :=
  @splitRule 26 66782142 6 9 2 2 4 [524294, 144, 131584, 65544, 896, 56] 34 (by decide +kernel) p901 c1470

theorem c1472 : goal 26 66782142 6 11 3 3 4 [144, 131584, 65544, 896, 56] :=
  @splitRule 26 66782142 6 10 3 3 4 [144, 131584, 65544, 896, 56] 524294 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p900 (by decide) (by decide) (by decide)) c1471

theorem c1473 : goal 26 66782142 6 12 3 3 4 [131584, 65544, 896, 56] :=
  @splitRule 26 66782142 6 11 3 3 4 [131584, 65544, 896, 56] 144 (by decide +kernel) p899 c1472

theorem c1474 : goal 26 66782143 7 12 3 3 4 [131584, 65544, 896, 65, 56, 7] :=
  @pinRule 26 66782143 6 12 3 3 4 [131584, 65544, 896, 65, 56, 7] 0 rfl c1473

theorem c1475 : goal 26 66784237 7 9 2 1 4 [524292, 160, 2112, 131584, 65544, 896, 65, 56, 7] :=
  @splitRule 26 66784237 7 8 2 1 4 [524292, 160, 2112, 131584, 65544, 896, 65, 56, 7] 65792 (by decide +kernel) p906 p907

theorem c1476 : goal 26 66784237 7 10 2 2 4 [160, 2112, 131584, 65544, 896, 65, 56, 7] :=
  @splitRule 26 66784237 7 9 2 2 4 [160, 2112, 131584, 65544, 896, 65, 56, 7] 524292 (by decide +kernel) p905 (expand (k' := 2) (z' := 2) (w' := 4) c1475 (by decide) (by decide) (by decide))

theorem c1477 : goal 26 66784237 7 11 3 3 4 [2112, 131584, 65544, 896, 65, 56, 7] :=
  @splitRule 26 66784237 7 10 3 3 4 [2112, 131584, 65544, 896, 65, 56, 7] 160 (by decide +kernel) p904 (expand (k' := 3) (z' := 3) (w' := 4) c1476 (by decide) (by decide) (by decide))

theorem c1478 : goal 26 66782015 6 9 3 2 4 [257, 18, 131584, 65544, 896, 56, 7] :=
  @splitRule 26 66782015 6 8 3 2 4 [257, 18, 131584, 65544, 896, 56, 7] 65568 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p909 (by decide) (by decide) (by decide)) p910

theorem c1479 : goal 26 66782015 6 10 3 2 4 [18, 131584, 65544, 896, 56, 7] :=
  @splitRule 26 66782015 6 9 3 2 4 [18, 131584, 65544, 896, 56, 7] 257 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p908 (by decide) (by decide) (by decide)) c1478

theorem c1480 : goal 26 66782079 7 10 3 2 4 [18, 2112, 131584, 65544, 896, 65, 56, 7] :=
  @pinRule 26 66782079 6 10 3 2 4 [18, 2112, 131584, 65544, 896, 65, 56, 7] 6 rfl c1479

theorem c1481 : goal 26 66652639 6 9 3 2 4 [2176, 18, 2112, 65544, 65, 56, 7] :=
  @splitRule 26 66652639 6 8 3 2 4 [2176, 18, 2112, 65544, 65, 56, 7] 384 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p911 (by decide) (by decide) (by decide)) p912

theorem c1482 : goal 26 66653151 7 9 3 2 4 [2176, 18, 2112, 131584, 65544, 896, 65, 56, 7] :=
  @pinRule 26 66653151 6 9 3 2 4 [2176, 18, 2112, 131584, 65544, 896, 65, 56, 7] 9 rfl c1481

theorem c1483 : goal 26 66784255 7 8 3 2 4 [65540, 131104, 2176, 18, 2112, 131584, 65544, 896, 65, 56, 7] :=
  @splitRule 26 66784255 7 7 3 2 4 [65540, 131104, 2176, 18, 2112, 131584, 65544, 896, 65, 56, 7] 524289 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p914 (by decide) (by decide) (by decide)) p915

theorem c1484 : goal 26 66784255 7 9 3 2 4 [131104, 2176, 18, 2112, 131584, 65544, 896, 65, 56, 7] :=
  @splitRule 26 66784255 7 8 3 2 4 [131104, 2176, 18, 2112, 131584, 65544, 896, 65, 56, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p913 (by decide) (by decide) (by decide)) c1483

theorem c1485 : goal 26 66784255 7 10 3 2 4 [2176, 18, 2112, 131584, 65544, 896, 65, 56, 7] :=
  @splitRule 26 66784255 7 9 3 2 4 [2176, 18, 2112, 131584, 65544, 896, 65, 56, 7] 131104 (by decide +kernel) c1482 c1484

theorem c1486 : goal 26 66784255 7 11 3 2 4 [18, 2112, 131584, 65544, 896, 65, 56, 7] :=
  @splitRule 26 66784255 7 10 3 2 4 [18, 2112, 131584, 65544, 896, 65, 56, 7] 2176 (by decide +kernel) c1480 c1485

theorem c1487 : goal 26 66784255 7 12 3 3 4 [2112, 131584, 65544, 896, 65, 56, 7] :=
  @splitRule 26 66784255 7 11 3 3 4 [2112, 131584, 65544, 896, 65, 56, 7] 18 (by decide +kernel) c1477 (expand (k' := 3) (z' := 3) (w' := 4) c1486 (by decide) (by decide) (by decide))

theorem c1488 : goal 26 66784255 7 13 3 3 4 [131584, 65544, 896, 65, 56, 7] :=
  @splitRule 26 66784255 7 12 3 3 4 [131584, 65544, 896, 65, 56, 7] 2112 (by decide +kernel) c1474 c1487

theorem c1489 : goal 26 66785279 8 14 3 3 4 [131584, 65544, 7168, 896, 65, 56, 7] :=
  @pairRule 26 66785279 7 13 3 3 4 [131584, 65544, 7168, 896, 65, 56, 7] 10 11 (by decide) rfl c1488

theorem c1490 : goal 26 66985912 7 12 3 3 4 [266240, 131584, 65544, 7168, 896, 56] :=
  @pinRule 26 66985912 6 12 3 3 4 [266240, 131584, 65544, 7168, 896, 56] 3 rfl c260

theorem c1491 : goal 26 67051368 7 9 2 1 4 [524320, 1280, 65600, 266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051368 7 8 2 1 4 [524320, 1280, 65600, 266240, 131584, 65544, 7168, 896, 56] 133120 (by decide +kernel) p918 p919

theorem c1492 : goal 26 67051368 7 10 2 2 4 [1280, 65600, 266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051368 7 9 2 2 4 [1280, 65600, 266240, 131584, 65544, 7168, 896, 56] 524320 (by decide +kernel) p917 (expand (k' := 2) (z' := 2) (w' := 4) c1491 (by decide) (by decide) (by decide))

theorem c1493 : goal 26 67051368 7 11 3 3 4 [65600, 266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051368 7 10 3 3 4 [65600, 266240, 131584, 65544, 7168, 896, 56] 1280 (by decide +kernel) p916 (expand (k' := 3) (z' := 3) (w' := 4) c1492 (by decide) (by decide) (by decide))

theorem c1494 : goal 26 66984888 6 9 3 2 4 [2056, 144, 266240, 131584, 7168, 896, 56] :=
  @splitRule 26 66984888 6 8 3 2 4 [2056, 144, 266240, 131584, 7168, 896, 56] 131328 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p921 (by decide) (by decide) (by decide)) p922

theorem c1495 : goal 26 66984888 6 10 3 2 4 [144, 266240, 131584, 7168, 896, 56] :=
  @splitRule 26 66984888 6 9 3 2 4 [144, 266240, 131584, 7168, 896, 56] 2056 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p920 (by decide) (by decide) (by decide)) c1494

theorem c1496 : goal 26 67050424 7 10 3 2 4 [144, 65600, 266240, 131584, 65544, 7168, 896, 56] :=
  @pinRule 26 67050424 6 10 3 2 4 [144, 65600, 266240, 131584, 65544, 7168, 896, 56] 16 rfl c1495

theorem c1497 : goal 26 66785016 6 9 3 2 4 [1088, 144, 65600, 131584, 65544, 896, 56] :=
  @splitRule 26 66785016 6 8 3 2 4 [1088, 144, 65600, 131584, 65544, 896, 56] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p923 (by decide) (by decide) (by decide)) p924

theorem c1498 : goal 26 66789112 7 9 3 2 4 [1088, 144, 65600, 266240, 131584, 65544, 7168, 896, 56] :=
  @pinRule 26 66789112 6 9 3 2 4 [1088, 144, 65600, 266240, 131584, 65544, 7168, 896, 56] 12 rfl c1497

theorem c1499 : goal 26 67051512 7 8 3 2 4 [131104, 262400, 1088, 144, 65600, 266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051512 7 7 3 2 4 [131104, 262400, 1088, 144, 65600, 266240, 131584, 65544, 7168, 896, 56] 524296 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p926 (by decide) (by decide) (by decide)) p927

theorem c1500 : goal 26 67051512 7 9 3 2 4 [262400, 1088, 144, 65600, 266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051512 7 8 3 2 4 [262400, 1088, 144, 65600, 266240, 131584, 65544, 7168, 896, 56] 131104 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p925 (by decide) (by decide) (by decide)) c1499

theorem c1501 : goal 26 67051512 7 10 3 2 4 [1088, 144, 65600, 266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051512 7 9 3 2 4 [1088, 144, 65600, 266240, 131584, 65544, 7168, 896, 56] 262400 (by decide +kernel) c1498 c1500

theorem c1502 : goal 26 67051512 7 11 3 2 4 [144, 65600, 266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051512 7 10 3 2 4 [144, 65600, 266240, 131584, 65544, 7168, 896, 56] 1088 (by decide +kernel) c1496 c1501

theorem c1503 : goal 26 67051512 7 12 3 3 4 [65600, 266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051512 7 11 3 3 4 [65600, 266240, 131584, 65544, 7168, 896, 56] 144 (by decide +kernel) c1493 (expand (k' := 3) (z' := 3) (w' := 4) c1502 (by decide) (by decide) (by decide))

theorem c1504 : goal 26 67051512 7 13 3 3 4 [266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051512 7 12 3 3 4 [266240, 131584, 65544, 7168, 896, 56] 65600 (by decide +kernel) c1490 c1503

theorem c1505 : goal 26 67051513 8 13 3 3 4 [266240, 131584, 65544, 7168, 896, 65, 56, 7] :=
  @pinRule 26 67051513 7 13 3 3 4 [266240, 131584, 65544, 7168, 896, 65, 56, 7] 0 rfl c1504

theorem c1506 : goal 26 66785208 5 9 2 2 4 [3088, 131584, 65544, 896, 56] :=
  @splitRule 26 66785208 5 8 2 2 4 [3088, 131584, 65544, 896, 56] 7864320 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 4) p929 (by decide) (by decide) (by decide)) p930

theorem c1507 : goal 26 66785208 5 10 3 3 4 [131584, 65544, 896, 56] :=
  @splitRule 26 66785208 5 9 3 3 4 [131584, 65544, 896, 56] 3088 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p928 (by decide) (by decide) (by decide)) c1506

theorem c1508 : goal 26 66789304 6 10 3 3 4 [266240, 131584, 65544, 7168, 896, 56] :=
  @pinRule 26 66789304 5 10 3 3 4 [266240, 131584, 65544, 7168, 896, 56] 12 rfl c1507

theorem c1509 : goal 26 66985968 5 9 3 3 4 [262212, 266240, 131584, 7168, 896] :=
  @splitRule 26 66985968 5 8 3 3 4 [262212, 266240, 131584, 7168, 896] 524464 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p931 (by decide) (by decide) (by decide)) p932

theorem c1510 : goal 26 66985976 6 9 3 3 4 [262212, 266240, 131584, 65544, 7168, 896, 56] :=
  @pinRule 26 66985976 5 9 3 3 4 [262212, 266240, 131584, 65544, 7168, 896, 56] 3 rfl c1509

theorem c1511 : goal 26 67051516 6 9 3 3 4 [65540, 262212, 266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051516 6 8 3 3 4 [65540, 262212, 266240, 131584, 65544, 7168, 896, 56] 263168 (by decide +kernel) p933 (expand (k' := 3) (z' := 3) (w' := 4) p934 (by decide) (by decide) (by decide))

theorem c1512 : goal 26 67051516 6 10 3 3 4 [262212, 266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051516 6 9 3 3 4 [262212, 266240, 131584, 65544, 7168, 896, 56] 65540 (by decide +kernel) c1510 c1511

theorem c1513 : goal 26 67051516 6 11 4 4 4 [266240, 131584, 65544, 7168, 896, 56] :=
  @splitRule 26 67051516 6 10 4 4 4 [266240, 131584, 65544, 7168, 896, 56] 262212 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c1508 (by decide) (by decide) (by decide)) c1512

theorem c1514 : goal 26 67051517 7 12 4 4 4 [266240, 131584, 65544, 7168, 896, 65, 56] :=
  @pairRule 26 67051517 6 11 4 4 4 [266240, 131584, 65544, 7168, 896, 65, 56] 0 6 (by decide) rfl c1513

theorem c1515 : goal 26 67051519 8 13 4 4 4 [6, 266240, 131584, 65544, 7168, 896, 65, 56, 7] :=
  @pairRule 26 67051519 7 12 4 4 4 [6, 266240, 131584, 65544, 7168, 896, 65, 56, 7] 1 2 (by decide) rfl c1514

theorem c1516 : goal 26 67051519 8 14 4 4 4 [266240, 131584, 65544, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67051519 8 13 4 4 4 [266240, 131584, 65544, 7168, 896, 65, 56, 7] 6 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1505 (by decide) (by decide) (by decide)) c1515

theorem c1517 : goal 26 67051519 8 15 4 4 4 [131584, 65544, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67051519 8 14 4 4 4 [131584, 65544, 7168, 896, 65, 56, 7] 266240 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1489 (by decide) (by decide) (by decide)) c1516

theorem c1518 : goal 26 67051519 8 16 4 4 4 [65544, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67051519 8 15 4 4 4 [65544, 7168, 896, 65, 56, 7] 131584 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1469 (by decide) (by decide) (by decide)) c1517

theorem c1519 : goal 26 67051519 8 17 4 4 4 [7168, 896, 65, 56, 7] :=
  @splitRule 26 67051519 8 16 4 4 4 [7168, 896, 65, 56, 7] 65544 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1453 (by decide) (by decide) (by decide)) c1518

theorem c1520 : goal 26 67037255 5 11 4 4 4 [57344, 65, 7] :=
  @splitRule 26 67037255 5 10 4 4 4 [57344, 65, 7] 10240 (by decide +kernel) p935 p936

theorem c1521 : goal 26 67038279 6 12 4 4 4 [57344, 7168, 65, 7] :=
  @pairRule 26 67038279 5 11 4 4 4 [57344, 7168, 65, 7] 10 11 (by decide) rfl c1520

theorem c1522 : goal 26 67038277 5 10 4 3 4 [139264, 57344, 65, 7] :=
  @splitRule 26 67038277 5 9 4 3 4 [139264, 57344, 65, 7] 16388 (by decide +kernel) p938 (expand (k' := 4) (z' := 3) (w' := 4) p939 (by decide) (by decide) (by decide))

theorem c1523 : goal 26 67042373 6 10 4 3 4 [139264, 4352, 57344, 7168, 65, 7] :=
  @pinRule 26 67042373 5 10 4 3 4 [139264, 4352, 57344, 7168, 65, 7] 12 rfl c1522

theorem c1524 : goal 26 67042631 6 9 4 3 4 [16448, 258, 139264, 4352, 57344, 7168, 65, 7] :=
  @splitRule 26 67042631 6 8 4 3 4 [16448, 258, 139264, 4352, 57344, 7168, 65, 7] 132096 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p941 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p942 (by decide) (by decide) (by decide))

theorem c1525 : goal 26 67042631 6 10 4 3 4 [258, 139264, 4352, 57344, 7168, 65, 7] :=
  @splitRule 26 67042631 6 9 4 3 4 [258, 139264, 4352, 57344, 7168, 65, 7] 16448 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p940 (by decide) (by decide) (by decide)) c1524

theorem c1526 : goal 26 67042631 6 11 4 3 4 [139264, 4352, 57344, 7168, 65, 7] :=
  @splitRule 26 67042631 6 10 4 3 4 [139264, 4352, 57344, 7168, 65, 7] 258 (by decide +kernel) c1523 c1525

theorem c1527 : goal 26 67042631 6 12 4 4 4 [4352, 57344, 7168, 65, 7] :=
  @splitRule 26 67042631 6 11 4 4 4 [4352, 57344, 7168, 65, 7] 139264 (by decide +kernel) p937 (expand (k' := 4) (z' := 4) (w' := 4) c1526 (by decide) (by decide) (by decide))

theorem c1528 : goal 26 67042631 6 13 4 4 4 [57344, 7168, 65, 7] :=
  @splitRule 26 67042631 6 12 4 4 4 [57344, 7168, 65, 7] 4352 (by decide +kernel) c1521 c1527

theorem c1529 : goal 26 67042759 7 14 4 4 4 [57344, 7168, 896, 65, 7] :=
  @pairRule 26 67042759 6 13 4 4 4 [57344, 7168, 896, 65, 7] 7 8 (by decide) rfl c1528

theorem c1530 : goal 26 66906565 5 10 4 3 4 [10240, 57344, 65, 7] :=
  @splitRule 26 66906565 5 9 4 3 4 [10240, 57344, 65, 7] 16388 (by decide +kernel) p944 (expand (k' := 4) (z' := 3) (w' := 4) p945 (by decide) (by decide) (by decide))

theorem c1531 : goal 26 66907077 6 10 4 3 4 [10240, 544, 57344, 896, 65, 7] :=
  @pinRule 26 66907077 5 10 4 3 4 [10240, 544, 57344, 896, 65, 7] 9 rfl c1530

theorem c1532 : goal 26 66907111 6 9 4 3 4 [16448, 34, 10240, 544, 57344, 896, 65, 7] :=
  @splitRule 26 66907111 6 8 4 3 4 [16448, 34, 10240, 544, 57344, 896, 65, 7] 2176 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p947 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p948 (by decide) (by decide) (by decide))

theorem c1533 : goal 26 66907111 6 10 4 3 4 [34, 10240, 544, 57344, 896, 65, 7] :=
  @splitRule 26 66907111 6 9 4 3 4 [34, 10240, 544, 57344, 896, 65, 7] 16448 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p946 (by decide) (by decide) (by decide)) c1532

theorem c1534 : goal 26 66907111 6 11 4 3 4 [10240, 544, 57344, 896, 65, 7] :=
  @splitRule 26 66907111 6 10 4 3 4 [10240, 544, 57344, 896, 65, 7] 34 (by decide +kernel) c1531 c1533

theorem c1535 : goal 26 66907111 6 12 4 4 4 [544, 57344, 896, 65, 7] :=
  @splitRule 26 66907111 6 11 4 4 4 [544, 57344, 896, 65, 7] 10240 (by decide +kernel) p943 (expand (k' := 4) (z' := 4) (w' := 4) c1534 (by decide) (by decide) (by decide))

theorem c1536 : goal 26 66908135 7 13 4 4 4 [544, 57344, 7168, 896, 65, 7] :=
  @pairRule 26 66908135 6 12 4 4 4 [544, 57344, 7168, 896, 65, 7] 10 11 (by decide) rfl c1535

theorem c1537 : goal 26 67018053 5 10 4 3 4 [135168, 7168, 65, 7] :=
  @splitRule 26 67018053 5 9 4 3 4 [135168, 7168, 65, 7] 1028 (by decide +kernel) p949 (expand (k' := 4) (z' := 3) (w' := 4) p950 (by decide) (by decide) (by decide))

theorem c1538 : goal 26 67034437 6 11 4 3 4 [135168, 57344, 7168, 65, 7] :=
  @pairRule 26 67034437 5 10 4 3 4 [135168, 57344, 7168, 65, 7] 14 15 (by decide) rfl c1537

theorem c1539 : goal 26 67033413 5 10 4 4 4 [135168, 7168, 65, 7] :=
  @splitRule 26 67033413 5 9 4 4 4 [135168, 7168, 65, 7] 49408 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p951 (by decide) (by decide) (by decide)) p952

theorem c1540 : goal 26 67041605 6 10 4 4 4 [8320, 135168, 57344, 7168, 65, 7] :=
  @pinRule 26 67041605 5 10 4 4 4 [8320, 135168, 57344, 7168, 65, 7] 13 rfl c1539

theorem c1541 : goal 26 67024069 6 9 2 2 4 [1152, 8320, 135168, 57344, 7168, 65, 7] :=
  @splitRule 26 67024069 6 8 2 2 4 [1152, 8320, 135168, 57344, 7168, 65, 7] 294912 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p953 (by decide) (by decide) (by decide)) p954

theorem c1542 : goal 26 67042757 6 9 3 2 4 [18688, 1152, 8320, 135168, 57344, 7168, 65, 7] :=
  @splitRule 26 67042757 6 8 3 2 4 [18688, 1152, 8320, 135168, 57344, 7168, 65, 7] 1280 (by decide +kernel) p955 (expand (k' := 3) (z' := 2) (w' := 4) p956 (by decide) (by decide) (by decide))

theorem c1543 : goal 26 67042757 6 10 4 3 4 [1152, 8320, 135168, 57344, 7168, 65, 7] :=
  @splitRule 26 67042757 6 9 4 3 4 [1152, 8320, 135168, 57344, 7168, 65, 7] 18688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c1541 (by decide) (by decide) (by decide)) c1542

theorem c1544 : goal 26 67042757 6 11 4 4 4 [8320, 135168, 57344, 7168, 65, 7] :=
  @splitRule 26 67042757 6 10 4 4 4 [8320, 135168, 57344, 7168, 65, 7] 1152 (by decide +kernel) c1540 (expand (k' := 4) (z' := 4) (w' := 4) c1543 (by decide) (by decide) (by decide))

theorem c1545 : goal 26 67042757 6 12 4 4 4 [135168, 57344, 7168, 65, 7] :=
  @splitRule 26 67042757 6 11 4 4 4 [135168, 57344, 7168, 65, 7] 8320 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1538 (by decide) (by decide) (by decide)) c1544

theorem c1546 : goal 26 67043269 7 12 4 4 4 [135168, 544, 57344, 7168, 896, 65, 7] :=
  @pinRule 26 67043269 6 12 4 4 4 [135168, 544, 57344, 7168, 896, 65, 7] 9 rfl c1545

theorem c1547 : goal 26 66984803 6 9 2 2 4 [34, 135168, 544, 7168, 896, 65, 7] :=
  @splitRule 26 66984803 6 8 2 2 4 [34, 135168, 544, 7168, 896, 65, 7] 262400 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p957 (by decide) (by decide) (by decide)) p958

theorem c1548 : goal 26 67017703 6 9 3 2 4 [32900, 34, 135168, 544, 7168, 896, 65, 7] :=
  @splitRule 26 67017703 6 8 3 2 4 [32900, 34, 135168, 544, 7168, 896, 65, 7] 32770 (by decide +kernel) p959 (expand (k' := 3) (z' := 2) (w' := 4) p960 (by decide) (by decide) (by decide))

theorem c1549 : goal 26 67017703 6 10 4 3 4 [34, 135168, 544, 7168, 896, 65, 7] :=
  @splitRule 26 67017703 6 9 4 3 4 [34, 135168, 544, 7168, 896, 65, 7] 32900 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c1547 (by decide) (by decide) (by decide)) c1548

theorem c1550 : goal 26 67034087 7 11 4 3 4 [34, 135168, 544, 57344, 7168, 896, 65, 7] :=
  @pairRule 26 67034087 6 10 4 3 4 [34, 135168, 544, 57344, 7168, 896, 65, 7] 14 15 (by decide) rfl c1549

theorem c1551 : goal 26 66781125 6 10 3 2 4 [9216, 135168, 57344, 7168, 896, 65, 7] :=
  @splitRule 26 66781125 6 9 3 2 4 [9216, 135168, 57344, 7168, 896, 65, 7] 516 (by decide +kernel) p961 p962

theorem c1552 : goal 26 66781157 7 10 3 2 4 [9216, 34, 135168, 544, 57344, 7168, 896, 65, 7] :=
  @pinRule 26 66781157 6 10 3 2 4 [9216, 34, 135168, 544, 57344, 7168, 896, 65, 7] 5 rfl c1551

theorem c1553 : goal 26 67043303 7 11 4 3 4 [9216, 34, 135168, 544, 57344, 7168, 896, 65, 7] :=
  @splitRule 26 67043303 7 10 4 3 4 [9216, 34, 135168, 544, 57344, 7168, 896, 65, 7] 262146 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c1552 (by decide) (by decide) (by decide)) p963

theorem c1554 : goal 26 67043303 7 12 4 3 4 [34, 135168, 544, 57344, 7168, 896, 65, 7] :=
  @splitRule 26 67043303 7 11 4 3 4 [34, 135168, 544, 57344, 7168, 896, 65, 7] 9216 (by decide +kernel) c1550 c1553

theorem c1555 : goal 26 67043303 7 13 4 4 4 [135168, 544, 57344, 7168, 896, 65, 7] :=
  @splitRule 26 67043303 7 12 4 4 4 [135168, 544, 57344, 7168, 896, 65, 7] 34 (by decide +kernel) c1546 (expand (k' := 4) (z' := 4) (w' := 4) c1554 (by decide) (by decide) (by decide))

theorem c1556 : goal 26 67043303 7 14 4 4 4 [544, 57344, 7168, 896, 65, 7] :=
  @splitRule 26 67043303 7 13 4 4 4 [544, 57344, 7168, 896, 65, 7] 135168 (by decide +kernel) c1536 c1555

theorem c1557 : goal 26 67043303 7 15 4 4 4 [57344, 7168, 896, 65, 7] :=
  @splitRule 26 67043303 7 14 4 4 4 [57344, 7168, 896, 65, 7] 544 (by decide +kernel) c1529 c1556

theorem c1558 : goal 26 67043319 8 16 4 4 4 [57344, 7168, 896, 65, 56, 7] :=
  @pairRule 26 67043319 7 15 4 4 4 [57344, 7168, 896, 65, 56, 7] 4 5 (by decide) rfl c1557

theorem c1559 : goal 26 66976808 6 9 2 1 4 [1056768, 528384, 262176, 65544, 57344, 7168, 56] :=
  @splitRule 26 66976808 6 8 2 1 4 [1056768, 528384, 262176, 65544, 57344, 7168, 56] 540672 (by decide +kernel) p967 (expand (k' := 2) (z' := 1) (w' := 4) p968 (by decide) (by decide) (by decide))

theorem c1560 : goal 26 66976808 6 10 2 1 4 [528384, 262176, 65544, 57344, 7168, 56] :=
  @splitRule 26 66976808 6 9 2 1 4 [528384, 262176, 65544, 57344, 7168, 56] 1056768 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p966 (by decide) (by decide) (by decide)) c1559

theorem c1561 : goal 26 66976808 6 11 2 1 4 [262176, 65544, 57344, 7168, 56] :=
  @splitRule 26 66976808 6 10 2 1 4 [262176, 65544, 57344, 7168, 56] 528384 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p965 (by decide) (by decide) (by decide)) c1560

theorem c1562 : goal 26 66976808 6 12 2 2 4 [65544, 57344, 7168, 56] :=
  @splitRule 26 66976808 6 11 2 2 4 [65544, 57344, 7168, 56] 262176 (by decide +kernel) p964 (expand (k' := 2) (z' := 2) (w' := 4) c1561 (by decide) (by decide) (by decide))

theorem c1563 : goal 26 66845736 5 10 3 2 4 [65544, 57344, 7168, 56] :=
  @splitRule 26 66845736 5 9 3 2 4 [65544, 57344, 7168, 56] 135168 (by decide +kernel) p969 p970

theorem c1564 : goal 26 66845992 6 11 3 2 4 [131332, 65544, 57344, 7168, 56] :=
  @pairRule 26 66845992 5 10 3 2 4 [131332, 65544, 57344, 7168, 56] 8 17 (by decide) rfl c1563

theorem c1565 : goal 26 67108140 6 10 3 2 4 [4352, 262148, 131332, 65544, 57344, 7168, 56] :=
  @splitRule 26 67108140 6 9 3 2 4 [4352, 262148, 131332, 65544, 57344, 7168, 56] 8224 (by decide +kernel) p972 p973

theorem c1566 : goal 26 67108140 6 11 3 3 4 [262148, 131332, 65544, 57344, 7168, 56] :=
  @splitRule 26 67108140 6 10 3 3 4 [262148, 131332, 65544, 57344, 7168, 56] 4352 (by decide +kernel) p971 (expand (k' := 3) (z' := 3) (w' := 4) c1565 (by decide) (by decide) (by decide))

theorem c1567 : goal 26 67108140 6 12 3 3 4 [131332, 65544, 57344, 7168, 56] :=
  @splitRule 26 67108140 6 11 3 3 4 [131332, 65544, 57344, 7168, 56] 262148 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c1564 (by decide) (by decide) (by decide)) c1566

theorem c1568 : goal 26 67108140 6 13 4 4 4 [65544, 57344, 7168, 56] :=
  @splitRule 26 67108140 6 12 4 4 4 [65544, 57344, 7168, 56] 131332 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c1562 (by decide) (by decide) (by decide)) c1567

theorem c1569 : goal 26 67108268 7 14 4 4 4 [65544, 57344, 7168, 896, 56] :=
  @pairRule 26 67108268 6 13 4 4 4 [65544, 57344, 7168, 896, 56] 7 8 (by decide) rfl c1568

theorem c1570 : goal 26 67077034 5 10 4 3 4 [514, 65544, 896, 56] :=
  @splitRule 26 67077034 5 9 4 3 4 [514, 65544, 896, 56] 160 (by decide +kernel) p974 (expand (k' := 4) (z' := 3) (w' := 4) p975 (by decide) (by decide) (by decide))

theorem c1571 : goal 26 67093418 6 11 4 3 4 [514, 65544, 57344, 896, 56] :=
  @pairRule 26 67093418 5 10 4 3 4 [514, 65544, 57344, 896, 56] 14 15 (by decide) rfl c1570

theorem c1572 : goal 26 67093290 5 10 4 4 4 [514, 65544, 896, 56] :=
  @splitRule 26 67093290 5 9 4 4 4 [514, 65544, 896, 56] 180224 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p976 (by decide) (by decide) (by decide)) p977

theorem c1573 : goal 26 67101482 6 10 4 4 4 [10240, 514, 65544, 57344, 896, 56] :=
  @pinRule 26 67101482 5 10 4 4 4 [10240, 514, 65544, 57344, 896, 56] 13 rfl c1572

theorem c1574 : goal 26 66955946 6 9 2 2 4 [2176, 10240, 514, 65544, 57344, 896, 56] :=
  @splitRule 26 66955946 6 8 2 2 4 [2176, 10240, 514, 65544, 57344, 896, 56] 262146 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p978 (by decide) (by decide) (by decide)) p979

theorem c1575 : goal 26 67103658 6 9 3 2 4 [147712, 2176, 10240, 514, 65544, 57344, 896, 56] :=
  @splitRule 26 67103658 6 8 3 2 4 [147712, 2176, 10240, 514, 65544, 57344, 896, 56] 131200 (by decide +kernel) p980 (expand (k' := 3) (z' := 2) (w' := 4) p981 (by decide) (by decide) (by decide))

theorem c1576 : goal 26 67103658 6 10 4 3 4 [2176, 10240, 514, 65544, 57344, 896, 56] :=
  @splitRule 26 67103658 6 9 4 3 4 [2176, 10240, 514, 65544, 57344, 896, 56] 147712 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c1574 (by decide) (by decide) (by decide)) c1575

theorem c1577 : goal 26 67103658 6 11 4 4 4 [10240, 514, 65544, 57344, 896, 56] :=
  @splitRule 26 67103658 6 10 4 4 4 [10240, 514, 65544, 57344, 896, 56] 2176 (by decide +kernel) c1573 (expand (k' := 4) (z' := 4) (w' := 4) c1576 (by decide) (by decide) (by decide))

theorem c1578 : goal 26 67103658 6 12 4 4 4 [514, 65544, 57344, 896, 56] :=
  @splitRule 26 67103658 6 11 4 4 4 [514, 65544, 57344, 896, 56] 10240 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1571 (by decide) (by decide) (by decide)) c1577

theorem c1579 : goal 26 67104682 7 13 4 4 4 [514, 65544, 57344, 7168, 896, 56] :=
  @pairRule 26 67104682 6 12 4 4 4 [514, 65544, 57344, 7168, 896, 56] 10 11 (by decide) rfl c1578

theorem c1580 : goal 26 67078954 5 10 4 4 4 [514, 65544, 896, 56] :=
  @splitRule 26 67078954 5 9 4 4 4 [514, 65544, 896, 56] 165888 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p976 (by decide) (by decide) (by decide)) p982

theorem c1581 : goal 26 67095338 6 11 4 4 4 [514, 65544, 57344, 896, 56] :=
  @pairRule 26 67095338 5 10 4 4 4 [514, 65544, 57344, 896, 56] 14 15 (by decide) rfl c1580

theorem c1582 : goal 26 67104554 6 10 3 2 4 [2306, 9216, 514, 65544, 57344, 896, 56] :=
  @splitRule 26 67104554 6 9 3 2 4 [2306, 9216, 514, 65544, 57344, 896, 56] 3072 (by decide +kernel) p984 p985

theorem c1583 : goal 26 67104554 6 11 4 3 4 [9216, 514, 65544, 57344, 896, 56] :=
  @splitRule 26 67104554 6 10 4 3 4 [9216, 514, 65544, 57344, 896, 56] 2306 (by decide +kernel) p983 c1582

theorem c1584 : goal 26 67104554 6 12 4 4 4 [514, 65544, 57344, 896, 56] :=
  @splitRule 26 67104554 6 11 4 4 4 [514, 65544, 57344, 896, 56] 9216 (by decide +kernel) c1581 (expand (k' := 4) (z' := 4) (w' := 4) c1583 (by decide) (by decide) (by decide))

theorem c1585 : goal 26 67108650 7 12 4 4 4 [4100, 514, 65544, 57344, 7168, 896, 56] :=
  @pinRule 26 67108650 6 12 4 4 4 [4100, 514, 65544, 57344, 7168, 896, 56] 12 rfl c1584

theorem c1586 : goal 26 67108748 7 11 4 3 4 [132, 4100, 514, 65544, 57344, 7168, 896, 56] :=
  @pinRule 26 67108748 6 11 4 3 4 [132, 4100, 514, 65544, 57344, 7168, 896, 56] 3 rfl c359

theorem c1587 : goal 26 66977196 6 9 3 2 4 [8224, 132, 4100, 65544, 57344, 7168, 896, 56] :=
  @splitRule 26 66977196 6 8 3 2 4 [8224, 132, 4100, 65544, 57344, 7168, 896, 56] 65792 (by decide +kernel) p987 (expand (k' := 3) (z' := 2) (w' := 4) p988 (by decide) (by decide) (by decide))

theorem c1588 : goal 26 66977196 6 10 3 2 4 [132, 4100, 65544, 57344, 7168, 896, 56] :=
  @splitRule 26 66977196 6 9 3 2 4 [132, 4100, 65544, 57344, 7168, 896, 56] 8224 (by decide +kernel) p986 c1587

theorem c1589 : goal 26 66977198 7 10 3 2 4 [34, 132, 4100, 514, 65544, 57344, 7168, 896, 56] :=
  @pinRule 26 66977198 6 10 3 2 4 [34, 132, 4100, 514, 65544, 57344, 7168, 896, 56] 1 rfl c1588

theorem c1590 : goal 26 67108782 7 9 3 1 4 [794880, 131584, 34, 132, 4100, 514, 65544, 57344, 7168, 896, 56] :=
  @splitRule 26 67108782 7 8 3 1 4 [794880, 131584, 34, 132, 4100, 514, 65544, 57344, 7168, 896, 56] 66560 (by decide +kernel) (expand (k' := 3) (z' := 1) (w' := 4) p990 (by decide) (by decide) (by decide)) p991

theorem c1591 : goal 26 67108782 7 10 4 2 4 [131584, 34, 132, 4100, 514, 65544, 57344, 7168, 896, 56] :=
  @splitRule 26 67108782 7 9 4 2 4 [131584, 34, 132, 4100, 514, 65544, 57344, 7168, 896, 56] 794880 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p989 (by decide) (by decide) (by decide)) c1590

theorem c1592 : goal 26 67108782 7 11 4 2 4 [34, 132, 4100, 514, 65544, 57344, 7168, 896, 56] :=
  @splitRule 26 67108782 7 10 4 2 4 [34, 132, 4100, 514, 65544, 57344, 7168, 896, 56] 131584 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) c1589 (by decide) (by decide) (by decide)) c1591

theorem c1593 : goal 26 67108782 7 12 4 3 4 [132, 4100, 514, 65544, 57344, 7168, 896, 56] :=
  @splitRule 26 67108782 7 11 4 3 4 [132, 4100, 514, 65544, 57344, 7168, 896, 56] 34 (by decide +kernel) c1586 (expand (k' := 4) (z' := 3) (w' := 4) c1592 (by decide) (by decide) (by decide))

theorem c1594 : goal 26 67108782 7 13 4 4 4 [4100, 514, 65544, 57344, 7168, 896, 56] :=
  @splitRule 26 67108782 7 12 4 4 4 [4100, 514, 65544, 57344, 7168, 896, 56] 132 (by decide +kernel) c1585 (expand (k' := 4) (z' := 4) (w' := 4) c1593 (by decide) (by decide) (by decide))

theorem c1595 : goal 26 67108782 7 14 4 4 4 [514, 65544, 57344, 7168, 896, 56] :=
  @splitRule 26 67108782 7 13 4 4 4 [514, 65544, 57344, 7168, 896, 56] 4100 (by decide +kernel) c1579 c1594

theorem c1596 : goal 26 67108782 7 15 4 4 4 [65544, 57344, 7168, 896, 56] :=
  @splitRule 26 67108782 7 14 4 4 4 [65544, 57344, 7168, 896, 56] 514 (by decide +kernel) c1569 c1595

theorem c1597 : goal 26 67108783 8 15 4 4 4 [65544, 57344, 7168, 896, 65, 56, 7] :=
  @pinRule 26 67108783 7 15 4 4 4 [65544, 57344, 7168, 896, 65, 56, 7] 0 rfl c1596

theorem c1598 : goal 26 67108167 6 12 4 4 4 [80, 57344, 7168, 65, 7] :=
  @pinRule 26 67108167 5 12 4 4 4 [80, 57344, 7168, 65, 7] 6 rfl c376

theorem c1599 : goal 26 67108175 7 12 4 4 4 [80, 65544, 57344, 7168, 65, 56, 7] :=
  @pinRule 26 67108175 6 12 4 4 4 [80, 65544, 57344, 7168, 65, 56, 7] 3 rfl c1598

theorem c1600 : goal 26 67108167 5 9 4 3 4 [9216, 4098, 57344, 7168, 65, 7] :=
  @splitRule 26 67108167 5 8 4 3 4 [9216, 4098, 57344, 7168, 65, 7] 258 (by decide +kernel) p994 (expand (k' := 4) (z' := 3) (w' := 4) p995 (by decide) (by decide) (by decide))

theorem c1601 : goal 26 67108167 5 10 4 3 4 [4098, 57344, 7168, 65, 7] :=
  @splitRule 26 67108167 5 9 4 3 4 [4098, 57344, 7168, 65, 7] 9216 (by decide +kernel) p993 c1600

theorem c1602 : goal 26 67108167 5 11 4 3 4 [57344, 7168, 65, 7] :=
  @splitRule 26 67108167 5 10 4 3 4 [57344, 7168, 65, 7] 4098 (by decide +kernel) p992 c1601

theorem c1603 : goal 26 67108175 6 12 4 3 4 [65544, 57344, 7168, 65, 7] :=
  @pairRule 26 67108175 5 11 4 3 4 [65544, 57344, 7168, 65, 7] 3 16 (by decide) rfl c1602

theorem c1604 : goal 26 67108191 7 12 4 3 4 [16, 80, 65544, 57344, 7168, 65, 56, 7] :=
  @pinRule 26 67108191 6 12 4 3 4 [16, 80, 65544, 57344, 7168, 65, 56, 7] 4 rfl c1603

theorem c1605 : goal 26 67108191 7 13 4 4 4 [80, 65544, 57344, 7168, 65, 56, 7] :=
  @splitRule 26 67108191 7 12 4 4 4 [80, 65544, 57344, 7168, 65, 56, 7] 16 (by decide +kernel) c1599 (expand (k' := 4) (z' := 4) (w' := 4) c1604 (by decide) (by decide) (by decide))

theorem c1606 : goal 26 67108319 8 14 4 4 4 [80, 65544, 57344, 7168, 896, 65, 56, 7] :=
  @pairRule 26 67108319 7 13 4 4 4 [80, 65544, 57344, 7168, 896, 65, 56, 7] 7 8 (by decide) rfl c1605

theorem c1607 : goal 26 66707549 6 9 1 1 4 [532480, 80, 65544, 57344, 65, 56, 7] :=
  @splitRule 26 66707549 6 8 1 1 4 [532480, 80, 65544, 57344, 65, 56, 7] 1048580 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 4) p997 (by decide) (by decide) (by decide)) p998

theorem c1608 : goal 26 66707549 6 10 1 1 4 [80, 65544, 57344, 65, 56, 7] :=
  @splitRule 26 66707549 6 9 1 1 4 [80, 65544, 57344, 65, 56, 7] 532480 (by decide +kernel) p996 c1607

theorem c1609 : goal 26 67103069 6 10 3 2 4 [395520, 80, 65544, 57344, 65, 56, 7] :=
  @splitRule 26 67103069 6 9 3 2 4 [395520, 80, 65544, 57344, 65, 56, 7] 260 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p999 (by decide) (by decide) (by decide)) p1000

theorem c1610 : goal 26 67103069 6 11 4 3 4 [80, 65544, 57344, 65, 56, 7] :=
  @splitRule 26 67103069 6 10 4 3 4 [80, 65544, 57344, 65, 56, 7] 395520 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c1608 (by decide) (by decide) (by decide)) c1609

theorem c1611 : goal 26 67103581 7 11 4 3 4 [544, 80, 65544, 57344, 896, 65, 56, 7] :=
  @pinRule 26 67103581 6 11 4 3 4 [544, 80, 65544, 57344, 896, 65, 56, 7] 9 rfl c1610

theorem c1612 : goal 26 67103615 7 11 4 3 4 [34, 544, 80, 65544, 57344, 896, 65, 56, 7] :=
  @splitRule 26 67103615 7 10 4 3 4 [34, 544, 80, 65544, 57344, 896, 65, 56, 7] 8196 (by decide +kernel) p1001 p1002

theorem c1613 : goal 26 67103615 7 12 4 3 4 [544, 80, 65544, 57344, 896, 65, 56, 7] :=
  @splitRule 26 67103615 7 11 4 3 4 [544, 80, 65544, 57344, 896, 65, 56, 7] 34 (by decide +kernel) c1611 c1612

theorem c1614 : goal 26 67104639 8 13 4 3 4 [544, 80, 65544, 57344, 7168, 896, 65, 56, 7] :=
  @pairRule 26 67104639 7 12 4 3 4 [544, 80, 65544, 57344, 7168, 896, 65, 56, 7] 10 11 (by decide) rfl c1613

theorem c1615 : goal 26 67083263 7 10 4 3 4 [384, 4224, 544, 80, 65544, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67083263 7 9 4 3 4 [384, 4224, 544, 80, 65544, 7168, 896, 65, 56, 7] 426000 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1004 (by decide) (by decide) (by decide)) p1005

theorem c1616 : goal 26 67083263 7 11 4 3 4 [4224, 544, 80, 65544, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67083263 7 10 4 3 4 [4224, 544, 80, 65544, 7168, 896, 65, 56, 7] 384 (by decide +kernel) p1003 c1615

theorem c1617 : goal 26 67099647 8 12 4 3 4 [4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] :=
  @pairRule 26 67099647 7 11 4 3 4 [4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] 14 15 (by decide) rfl c1616

theorem c1618 : goal 26 67106703 7 10 4 4 4 [9216, 4224, 544, 65544, 57344, 7168, 896, 56, 7] :=
  @pinRule 26 67106703 6 10 4 4 4 [9216, 4224, 544, 65544, 57344, 7168, 896, 56, 7] 3 rfl c398

theorem c1619 : goal 26 67106735 7 11 4 4 4 [9216, 4224, 544, 65544, 57344, 7168, 896, 56, 7] :=
  @splitRule 26 67106735 7 10 4 4 4 [9216, 4224, 544, 65544, 57344, 7168, 896, 56, 7] 32 (by decide +kernel) c1618 (expand (k' := 4) (z' := 4) (w' := 4) p1006 (by decide) (by decide) (by decide))

theorem c1620 : goal 26 67106799 8 11 4 4 4 [9216, 4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] :=
  @pinRule 26 67106799 7 11 4 4 4 [9216, 4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] 6 rfl c1619

theorem c1621 : goal 26 67108863 8 10 4 2 4 [16448, 2064, 9216, 4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67108863 8 9 4 2 4 [16448, 2064, 9216, 4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] 4096 (by decide +kernel) p1008 p1009

theorem c1622 : goal 26 67108863 8 11 4 3 4 [2064, 9216, 4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67108863 8 10 4 3 4 [2064, 9216, 4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] 16448 (by decide +kernel) p1007 (expand (k' := 4) (z' := 3) (w' := 4) c1621 (by decide) (by decide) (by decide))

theorem c1623 : goal 26 67108863 8 12 4 4 4 [9216, 4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67108863 8 11 4 4 4 [9216, 4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] 2064 (by decide +kernel) c1620 (expand (k' := 4) (z' := 4) (w' := 4) c1622 (by decide) (by decide) (by decide))

theorem c1624 : goal 26 67108863 8 13 4 4 4 [4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67108863 8 12 4 4 4 [4224, 544, 80, 65544, 57344, 7168, 896, 65, 56, 7] 9216 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1617 (by decide) (by decide) (by decide)) c1623

theorem c1625 : goal 26 67108863 8 14 4 4 4 [544, 80, 65544, 57344, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67108863 8 13 4 4 4 [544, 80, 65544, 57344, 7168, 896, 65, 56, 7] 4224 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1614 (by decide) (by decide) (by decide)) c1624

theorem c1626 : goal 26 67108863 8 15 4 4 4 [80, 65544, 57344, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67108863 8 14 4 4 4 [80, 65544, 57344, 7168, 896, 65, 56, 7] 544 (by decide +kernel) c1606 c1625

theorem c1627 : goal 26 67108863 8 16 4 4 4 [65544, 57344, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67108863 8 15 4 4 4 [65544, 57344, 7168, 896, 65, 56, 7] 80 (by decide +kernel) c1597 c1626

theorem c1628 : goal 26 67108863 8 17 4 4 4 [57344, 7168, 896, 65, 56, 7] :=
  @splitRule 26 67108863 8 16 4 4 4 [57344, 7168, 896, 65, 56, 7] 65544 (by decide +kernel) c1558 c1627

theorem c1629 : goal 26 67108863 8 18 5 5 4 [7168, 896, 65, 56, 7] :=
  @splitRule 26 67108863 8 17 5 5 4 [7168, 896, 65, 56, 7] 57344 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c1519 (by decide) (by decide) (by decide)) c1628

theorem c1630 : goal 26 67108863 8 19 6 6 4 [896, 65, 56, 7] :=
  @splitRule 26 67108863 8 18 6 6 4 [896, 65, 56, 7] 7168 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c1427 (by decide) (by decide) (by decide)) c1629

theorem c1631 : goal 26 67108863 8 20 7 7 4 [65, 56, 7] :=
  @splitRule 26 67108863 8 19 7 7 4 [65, 56, 7] 896 (by decide +kernel) (expand (k' := 6) (z' := 7) (w' := 4) c1311 (by decide) (by decide) (by decide)) c1630

theorem c1632 : goal 26 66977991 5 10 2 2 4 [192, 65, 7] :=
  @splitRule 26 66977991 5 9 2 2 4 [192, 65, 7] 131074 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1012 (by decide) (by decide) (by decide)) p1013

theorem c1633 : goal 26 67043527 6 11 2 2 4 [196608, 192, 65, 7] :=
  @pairRule 26 67043527 5 10 2 2 4 [196608, 192, 65, 7] 16 17 (by decide) rfl c1632

theorem c1634 : goal 26 67043527 6 12 2 2 4 [192, 65, 7] :=
  @splitRule 26 67043527 6 11 2 2 4 [192, 65, 7] 196608 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1011 (by decide) (by decide) (by decide)) c1633

theorem c1635 : goal 26 67076295 5 10 2 2 4 [32770, 192, 65, 7] :=
  @splitRule 26 67076295 5 9 2 2 4 [32770, 192, 65, 7] 65664 (by decide +kernel) p1015 p1016

theorem c1636 : goal 26 67076295 5 11 2 2 4 [192, 65, 7] :=
  @splitRule 26 67076295 5 10 2 2 4 [192, 65, 7] 32770 (by decide +kernel) p1014 c1635

theorem c1637 : goal 26 67092679 6 12 2 2 4 [49152, 192, 65, 7] :=
  @pairRule 26 67092679 5 11 2 2 4 [49152, 192, 65, 7] 14 15 (by decide) rfl c1636

theorem c1638 : goal 26 67092679 6 13 2 2 4 [192, 65, 7] :=
  @splitRule 26 67092679 6 12 2 2 4 [192, 65, 7] 49152 (by decide +kernel) c1634 c1637

theorem c1639 : goal 26 67100871 7 14 2 2 4 [24576, 192, 65, 7] :=
  @pairRule 26 67100871 6 13 2 2 4 [24576, 192, 65, 7] 13 14 (by decide) rfl c1638

theorem c1640 : goal 26 67100871 7 15 2 2 4 [192, 65, 7] :=
  @splitRule 26 67100871 7 14 2 2 4 [192, 65, 7] 24576 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1010 (by decide) (by decide) (by decide)) c1639

theorem c1641 : goal 26 67100869 6 13 4 3 4 [192, 65, 7] :=
  @splitRule 26 67100869 6 12 4 3 4 [192, 65, 7] 24576 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1017 (by decide) (by decide) (by decide)) p1018

theorem c1642 : goal 26 67096647 6 12 4 3 4 [4098, 192, 65, 7] :=
  @pinRule 26 67096647 5 12 4 3 4 [4098, 192, 65, 7] 6 rfl c424

theorem c1643 : goal 26 66990279 6 11 2 2 4 [8320, 4098, 192, 65, 7] :=
  @splitRule 26 66990279 6 10 2 2 4 [8320, 4098, 192, 65, 7] 4096 (by decide +kernel) p1019 (expand (k' := 2) (z' := 2) (w' := 4) p1020 (by decide) (by decide) (by decide))

theorem c1644 : goal 26 67104967 6 11 4 3 4 [114688, 8320, 4098, 192, 65, 7] :=
  @splitRule 26 67104967 6 10 4 3 4 [114688, 8320, 4098, 192, 65, 7] 4100 (by decide +kernel) p1021 (expand (k' := 4) (z' := 3) (w' := 4) p1022 (by decide) (by decide) (by decide))

theorem c1645 : goal 26 67104967 6 12 5 4 4 [8320, 4098, 192, 65, 7] :=
  @splitRule 26 67104967 6 11 5 4 4 [8320, 4098, 192, 65, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1643 (by decide) (by decide) (by decide)) c1644

theorem c1646 : goal 26 67104967 6 13 5 4 4 [4098, 192, 65, 7] :=
  @splitRule 26 67104967 6 12 5 4 4 [4098, 192, 65, 7] 8320 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1642 (by decide) (by decide) (by decide)) c1645

theorem c1647 : goal 26 67104967 6 14 5 4 4 [192, 65, 7] :=
  @splitRule 26 67104967 6 13 5 4 4 [192, 65, 7] 4098 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1641 (by decide) (by decide) (by decide)) c1646

theorem c1648 : goal 26 67107015 7 15 5 4 4 [6144, 192, 65, 7] :=
  @pairRule 26 67107015 6 14 5 4 4 [6144, 192, 65, 7] 11 12 (by decide) rfl c1647

theorem c1649 : goal 26 67107015 7 16 5 4 4 [192, 65, 7] :=
  @splitRule 26 67107015 7 15 5 4 4 [192, 65, 7] 6144 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1640 (by decide) (by decide) (by decide)) c1648

theorem c1650 : goal 26 67076295 5 10 2 2 4 [32770, 192, 65, 7] :=
  @splitRule 26 67076295 5 9 2 2 4 [32770, 192, 65, 7] 65664 (by decide +kernel) p1023 p1016

theorem c1651 : goal 26 67076295 5 11 2 2 4 [192, 65, 7] :=
  @splitRule 26 67076295 5 10 2 2 4 [192, 65, 7] 32770 (by decide +kernel) p1014 c1650

theorem c1652 : goal 26 67092679 6 12 2 2 4 [49152, 192, 65, 7] :=
  @pairRule 26 67092679 5 11 2 2 4 [49152, 192, 65, 7] 14 15 (by decide) rfl c1651

theorem c1653 : goal 26 67092679 6 13 2 2 4 [192, 65, 7] :=
  @splitRule 26 67092679 6 12 2 2 4 [192, 65, 7] 49152 (by decide +kernel) c1634 c1652

theorem c1654 : goal 26 66977991 5 10 2 2 4 [192, 65, 7] :=
  @splitRule 26 66977991 5 9 2 2 4 [192, 65, 7] 131074 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1012 (by decide) (by decide) (by decide)) p1024

theorem c1655 : goal 26 67084487 5 9 3 3 4 [393218, 106496, 192, 65, 7] :=
  @splitRule 26 67084487 5 8 3 3 4 [393218, 106496, 192, 65, 7] 132 (by decide +kernel) p1026 (expand (k' := 3) (z' := 3) (w' := 4) p1027 (by decide) (by decide) (by decide))

theorem c1656 : goal 26 67084487 5 10 4 4 4 [106496, 192, 65, 7] :=
  @splitRule 26 67084487 5 9 4 4 4 [106496, 192, 65, 7] 393218 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p1025 (by decide) (by decide) (by decide)) c1655

theorem c1657 : goal 26 67084487 5 11 5 5 4 [192, 65, 7] :=
  @splitRule 26 67084487 5 10 5 5 4 [192, 65, 7] 106496 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c1654 (by decide) (by decide) (by decide)) c1656

theorem c1658 : goal 26 67088583 6 12 5 5 4 [13312, 192, 65, 7] :=
  @pairRule 26 67088583 5 11 5 5 4 [13312, 192, 65, 7] 12 13 (by decide) rfl c1657

theorem c1659 : goal 26 67092679 5 9 3 3 4 [393218, 114688, 192, 65, 7] :=
  @splitRule 26 67092679 5 8 3 3 4 [393218, 114688, 192, 65, 7] 132 (by decide +kernel) p1029 (expand (k' := 3) (z' := 3) (w' := 4) p1030 (by decide) (by decide) (by decide))

theorem c1660 : goal 26 67092679 5 10 4 4 4 [114688, 192, 65, 7] :=
  @splitRule 26 67092679 5 9 4 4 4 [114688, 192, 65, 7] 393218 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p1028 (by decide) (by decide) (by decide)) c1659

theorem c1661 : goal 26 67092679 5 11 5 5 4 [192, 65, 7] :=
  @splitRule 26 67092679 5 10 5 5 4 [192, 65, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c1654 (by decide) (by decide) (by decide)) c1660

theorem c1662 : goal 26 67093703 6 11 5 5 4 [17408, 13312, 192, 65, 7] :=
  @pinRule 26 67093703 5 11 5 5 4 [17408, 13312, 192, 65, 7] 10 rfl c1661

theorem c1663 : goal 26 67100871 4 9 5 4 4 [192, 65, 7] :=
  @splitRule 26 67100871 4 8 5 4 4 [192, 65, 7] 24578 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1031 (by decide) (by decide) (by decide)) p1032

theorem c1664 : goal 26 67101895 5 10 5 4 4 [17408, 192, 65, 7] :=
  @pairRule 26 67101895 4 9 5 4 4 [17408, 192, 65, 7] 10 14 (by decide) rfl c1663

theorem c1665 : goal 26 67105991 6 11 5 4 4 [12288, 17408, 13312, 192, 65, 7] :=
  @pairRule 26 67105991 5 10 5 4 4 [12288, 17408, 13312, 192, 65, 7] 12 13 (by decide) rfl c1664

theorem c1666 : goal 26 67105991 6 12 5 5 4 [17408, 13312, 192, 65, 7] :=
  @splitRule 26 67105991 6 11 5 5 4 [17408, 13312, 192, 65, 7] 12288 (by decide +kernel) c1662 (expand (k' := 5) (z' := 5) (w' := 4) c1665 (by decide) (by decide) (by decide))

theorem c1667 : goal 26 67105991 6 13 5 5 4 [13312, 192, 65, 7] :=
  @splitRule 26 67105991 6 12 5 5 4 [13312, 192, 65, 7] 17408 (by decide +kernel) c1658 c1666

theorem c1668 : goal 26 67105991 6 14 6 6 4 [192, 65, 7] :=
  @splitRule 26 67105991 6 13 6 6 4 [192, 65, 7] 13312 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c1653 (by decide) (by decide) (by decide)) c1667

theorem c1669 : goal 26 67106503 7 15 6 6 4 [1568, 192, 65, 7] :=
  @pairRule 26 67106503 6 14 6 6 4 [1568, 192, 65, 7] 9 10 (by decide) rfl c1668

theorem c1670 : goal 26 67096100 5 11 5 4 4 [49156, 2080, 1568] :=
  @splitRule 26 67096100 5 10 5 4 4 [49156, 2080, 1568] 65540 (by decide +kernel) p1034 p1035

theorem c1671 : goal 26 67096100 5 12 6 5 4 [2080, 1568] :=
  @splitRule 26 67096100 5 11 6 5 4 [2080, 1568] 49156 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p1033 (by decide) (by decide) (by decide)) c1670

theorem c1672 : goal 26 67096102 6 13 6 5 4 [2080, 1568, 7] :=
  @pairRule 26 67096102 5 12 6 5 4 [2080, 1568, 7] 1 2 (by decide) rfl c1671

theorem c1673 : goal 26 66989607 6 9 3 2 4 [131076, 917504, 514, 8193, 2080, 1568, 7] :=
  @splitRule 26 66989607 6 8 3 2 4 [131076, 917504, 514, 8193, 2080, 1568, 7] 3072 (by decide +kernel) p1039 (expand (k' := 3) (z' := 2) (w' := 4) p1040 (by decide) (by decide) (by decide))

theorem c1674 : goal 26 66989607 6 10 3 2 4 [917504, 514, 8193, 2080, 1568, 7] :=
  @splitRule 26 66989607 6 9 3 2 4 [917504, 514, 8193, 2080, 1568, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1038 (by decide) (by decide) (by decide)) c1673

theorem c1675 : goal 26 66989607 6 11 4 3 4 [514, 8193, 2080, 1568, 7] :=
  @splitRule 26 66989607 6 10 4 3 4 [514, 8193, 2080, 1568, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1037 (by decide) (by decide) (by decide)) c1674

theorem c1676 : goal 26 66989607 6 12 4 3 4 [8193, 2080, 1568, 7] :=
  @splitRule 26 66989607 6 11 4 3 4 [8193, 2080, 1568, 7] 514 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1036 (by decide) (by decide) (by decide)) c1675

theorem c1677 : goal 26 67102245 6 10 4 3 4 [147456, 114688, 8193, 2080, 1568, 7] :=
  @pinRule 26 67102245 5 10 4 3 4 [147456, 114688, 8193, 2080, 1568, 7] 5 rfl c501

theorem c1678 : goal 26 67104295 6 9 4 3 4 [40960, 2050, 147456, 114688, 8193, 2080, 1568, 7] :=
  @splitRule 26 67104295 6 8 4 3 4 [40960, 2050, 147456, 114688, 8193, 2080, 1568, 7] 131584 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1043 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p1044 (by decide) (by decide) (by decide))

theorem c1679 : goal 26 67104295 6 10 4 3 4 [2050, 147456, 114688, 8193, 2080, 1568, 7] :=
  @splitRule 26 67104295 6 9 4 3 4 [2050, 147456, 114688, 8193, 2080, 1568, 7] 40960 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1042 (by decide) (by decide) (by decide)) c1678

theorem c1680 : goal 26 67104295 6 11 4 3 4 [147456, 114688, 8193, 2080, 1568, 7] :=
  @splitRule 26 67104295 6 10 4 3 4 [147456, 114688, 8193, 2080, 1568, 7] 2050 (by decide +kernel) c1677 c1679

theorem c1681 : goal 26 67104295 6 12 5 4 4 [114688, 8193, 2080, 1568, 7] :=
  @splitRule 26 67104295 6 11 5 4 4 [114688, 8193, 2080, 1568, 7] 147456 (by decide +kernel) p1041 (expand (k' := 5) (z' := 4) (w' := 4) c1680 (by decide) (by decide) (by decide))

theorem c1682 : goal 26 67104295 6 13 6 5 4 [8193, 2080, 1568, 7] :=
  @splitRule 26 67104295 6 12 6 5 4 [8193, 2080, 1568, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1676 (by decide) (by decide) (by decide)) c1681

theorem c1683 : goal 26 67104295 6 14 6 5 4 [2080, 1568, 7] :=
  @splitRule 26 67104295 6 13 6 5 4 [2080, 1568, 7] 8193 (by decide +kernel) c1672 c1682

theorem c1684 : goal 26 67104359 7 14 6 5 4 [2080, 1568, 192, 65, 7] :=
  @pinRule 26 67104359 6 14 6 5 4 [2080, 1568, 192, 65, 7] 6 rfl c1683

theorem c1685 : goal 26 67100743 5 11 5 4 4 [57344, 65, 7] :=
  @splitRule 26 67100743 5 10 5 4 4 [57344, 65, 7] 73728 (by decide +kernel) p1046 p1047

theorem c1686 : goal 26 67100743 5 12 6 5 4 [65, 7] :=
  @splitRule 26 67100743 5 11 6 5 4 [65, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p1045 (by decide) (by decide) (by decide)) c1685

theorem c1687 : goal 26 67100871 6 12 6 5 4 [4224, 192, 65, 7] :=
  @pinRule 26 67100871 5 12 6 5 4 [4224, 192, 65, 7] 7 rfl c1686

theorem c1688 : goal 26 67092679 5 10 5 4 4 [114688, 192, 65, 7] :=
  @splitRule 26 67092679 5 9 5 4 4 [114688, 192, 65, 7] 393218 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1048 (by decide) (by decide) (by decide)) p1049

theorem c1689 : goal 26 67092679 5 11 6 5 4 [192, 65, 7] :=
  @splitRule 26 67092679 5 10 6 5 4 [192, 65, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1632 (by decide) (by decide) (by decide)) c1688

theorem c1690 : goal 26 67096775 6 11 6 5 4 [6144, 4224, 192, 65, 7] :=
  @pinRule 26 67096775 5 11 6 5 4 [6144, 4224, 192, 65, 7] 12 rfl c1689

theorem c1691 : goal 26 67100743 4 10 6 4 4 [65, 7] :=
  @splitRule 26 67100743 4 9 6 4 4 [65, 7] 57344 (by decide +kernel) p1050 (expand (k' := 5) (z' := 3) (w' := 4) p1051 (by decide) (by decide) (by decide))

theorem c1692 : goal 26 67102791 5 10 6 4 4 [10240, 6144, 65, 7] :=
  @pinRule 26 67102791 4 10 6 4 4 [10240, 6144, 65, 7] 11 rfl c1691

theorem c1693 : goal 26 67102919 6 10 6 4 4 [10240, 6144, 4224, 192, 65, 7] :=
  @pinRule 26 67102919 5 10 6 4 4 [10240, 6144, 4224, 192, 65, 7] 7 rfl c1692

theorem c1694 : goal 26 67100871 4 9 6 4 4 [192, 65, 7] :=
  @splitRule 26 67100871 4 8 6 4 4 [192, 65, 7] 24578 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1031 (by decide) (by decide) (by decide)) p1052

theorem c1695 : goal 26 67102919 5 10 6 4 4 [10240, 192, 65, 7] :=
  @pairRule 26 67102919 4 9 6 4 4 [10240, 192, 65, 7] 11 13 (by decide) rfl c1694

theorem c1696 : goal 26 67107015 6 10 6 4 4 [4096, 10240, 6144, 4224, 192, 65, 7] :=
  @pinRule 26 67107015 5 10 6 4 4 [4096, 10240, 6144, 4224, 192, 65, 7] 12 rfl c1695

theorem c1697 : goal 26 67107015 6 11 6 4 4 [10240, 6144, 4224, 192, 65, 7] :=
  @splitRule 26 67107015 6 10 6 4 4 [10240, 6144, 4224, 192, 65, 7] 4096 (by decide +kernel) c1693 c1696

theorem c1698 : goal 26 67107015 6 12 6 5 4 [6144, 4224, 192, 65, 7] :=
  @splitRule 26 67107015 6 11 6 5 4 [6144, 4224, 192, 65, 7] 10240 (by decide +kernel) c1690 (expand (k' := 6) (z' := 5) (w' := 4) c1697 (by decide) (by decide) (by decide))

theorem c1699 : goal 26 67107015 6 13 6 5 4 [4224, 192, 65, 7] :=
  @splitRule 26 67107015 6 12 6 5 4 [4224, 192, 65, 7] 6144 (by decide +kernel) c1687 c1698

theorem c1700 : goal 26 67107047 7 13 6 5 4 [4224, 2080, 1568, 192, 65, 7] :=
  @pinRule 26 67107047 6 13 6 5 4 [4224, 2080, 1568, 192, 65, 7] 5 rfl c1699

theorem c1701 : goal 26 67080391 5 10 5 4 4 [4224, 192, 65, 7] :=
  @splitRule 26 67080391 5 9 5 4 4 [4224, 192, 65, 7] 36864 (by decide +kernel) p1053 p1054

theorem c1702 : goal 26 67108039 5 9 5 3 4 [66, 27648, 4224, 192, 65, 7] :=
  @splitRule 26 67108039 5 8 5 3 4 [66, 27648, 4224, 192, 65, 7] 1028 (by decide +kernel) p1056 (expand (k' := 5) (z' := 3) (w' := 4) p1057 (by decide) (by decide) (by decide))

theorem c1703 : goal 26 67108039 5 10 5 4 4 [27648, 4224, 192, 65, 7] :=
  @splitRule 26 67108039 5 9 5 4 4 [27648, 4224, 192, 65, 7] 66 (by decide +kernel) p1055 (expand (k' := 5) (z' := 4) (w' := 4) c1702 (by decide) (by decide) (by decide))

theorem c1704 : goal 26 67108039 5 11 6 5 4 [4224, 192, 65, 7] :=
  @splitRule 26 67108039 5 10 6 5 4 [4224, 192, 65, 7] 27648 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1701 (by decide) (by decide) (by decide)) c1703

theorem c1705 : goal 26 67108071 6 12 6 5 4 [4224, 2080, 192, 65, 7] :=
  @pairRule 26 67108071 5 11 6 5 4 [4224, 2080, 192, 65, 7] 5 11 (by decide) rfl c1704

theorem c1706 : goal 26 67108583 7 13 6 5 4 [1536, 4224, 2080, 1568, 192, 65, 7] :=
  @pairRule 26 67108583 6 12 6 5 4 [1536, 4224, 2080, 1568, 192, 65, 7] 9 10 (by decide) rfl c1705

theorem c1707 : goal 26 67108583 7 14 6 5 4 [4224, 2080, 1568, 192, 65, 7] :=
  @splitRule 26 67108583 7 13 6 5 4 [4224, 2080, 1568, 192, 65, 7] 1536 (by decide +kernel) c1700 c1706

theorem c1708 : goal 26 67108583 7 15 6 5 4 [2080, 1568, 192, 65, 7] :=
  @splitRule 26 67108583 7 14 6 5 4 [2080, 1568, 192, 65, 7] 4224 (by decide +kernel) c1684 c1707

theorem c1709 : goal 26 67108583 7 16 6 6 4 [1568, 192, 65, 7] :=
  @splitRule 26 67108583 7 15 6 6 4 [1568, 192, 65, 7] 2080 (by decide +kernel) c1669 (expand (k' := 6) (z' := 6) (w' := 4) c1708 (by decide) (by decide) (by decide))

theorem c1710 : goal 26 67108583 7 17 7 7 4 [192, 65, 7] :=
  @splitRule 26 67108583 7 16 7 7 4 [192, 65, 7] 1568 (by decide +kernel) (expand (k' := 6) (z' := 7) (w' := 4) c1649 (by decide) (by decide) (by decide)) c1709

theorem c1711 : goal 26 67108599 8 18 7 7 4 [192, 65, 56, 7] :=
  @pairRule 26 67108599 7 17 7 7 4 [192, 65, 56, 7] 4 5 (by decide) rfl c1710

theorem c1712 : goal 26 67092792 5 12 4 3 4 [264, 56] :=
  @splitRule 26 67092792 5 11 4 3 4 [264, 56] 16400 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1059 (by decide) (by decide) (by decide)) p1060

theorem c1713 : goal 26 67100984 6 13 4 3 4 [24576, 264, 56] :=
  @pairRule 26 67100984 5 12 4 3 4 [24576, 264, 56] 13 14 (by decide) rfl c1712

theorem c1714 : goal 26 67100984 6 14 4 3 4 [264, 56] :=
  @splitRule 26 67100984 6 13 4 3 4 [264, 56] 24576 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1058 (by decide) (by decide) (by decide)) c1713

theorem c1715 : goal 26 67096888 5 11 5 4 4 [53248, 264, 56] :=
  @splitRule 26 67096888 5 10 5 4 4 [53248, 264, 56] 69632 (by decide +kernel) p1062 p1063

theorem c1716 : goal 26 67096888 5 12 6 5 4 [264, 56] :=
  @splitRule 26 67096888 5 11 6 5 4 [264, 56] 53248 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p1061 (by decide) (by decide) (by decide)) c1715

theorem c1717 : goal 26 67098936 6 13 6 5 4 [6148, 264, 56] :=
  @pairRule 26 67098936 5 12 6 5 4 [6148, 264, 56] 11 12 (by decide) rfl c1716

theorem c1718 : goal 26 66992444 6 9 3 2 4 [131104, 917504, 2064, 8196, 6148, 264, 56] :=
  @splitRule 26 66992444 6 8 3 2 4 [131104, 917504, 2064, 8196, 6148, 264, 56] 12288 (by decide +kernel) p1067 (expand (k' := 3) (z' := 2) (w' := 4) p1068 (by decide) (by decide) (by decide))

theorem c1719 : goal 26 66992444 6 10 3 2 4 [917504, 2064, 8196, 6148, 264, 56] :=
  @splitRule 26 66992444 6 9 3 2 4 [917504, 2064, 8196, 6148, 264, 56] 131104 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1066 (by decide) (by decide) (by decide)) c1718

theorem c1720 : goal 26 66992444 6 11 4 3 4 [2064, 8196, 6148, 264, 56] :=
  @splitRule 26 66992444 6 10 4 3 4 [2064, 8196, 6148, 264, 56] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1065 (by decide) (by decide) (by decide)) c1719

theorem c1721 : goal 26 66992444 6 12 4 3 4 [8196, 6148, 264, 56] :=
  @splitRule 26 66992444 6 11 4 3 4 [8196, 6148, 264, 56] 2064 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1064 (by decide) (by decide) (by decide)) c1720

theorem c1722 : goal 26 67104820 5 10 4 3 4 [147456, 114688, 8196, 6148] :=
  @splitRule 26 67104820 5 9 4 3 4 [147456, 114688, 8196, 6148] 36864 (by decide +kernel) p1070 (expand (k' := 4) (z' := 3) (w' := 4) p1071 (by decide) (by decide) (by decide))

theorem c1723 : goal 26 67104828 6 10 4 3 4 [147456, 114688, 8196, 6148, 264, 56] :=
  @pinRule 26 67104828 5 10 4 3 4 [147456, 114688, 8196, 6148, 264, 56] 3 rfl c1722

theorem c1724 : goal 26 67107132 6 9 4 3 4 [40960, 2304, 147456, 114688, 8196, 6148, 264, 56] :=
  @splitRule 26 67107132 6 8 4 3 4 [40960, 2304, 147456, 114688, 8196, 6148, 264, 56] 131088 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1073 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p1074 (by decide) (by decide) (by decide))

theorem c1725 : goal 26 67107132 6 10 4 3 4 [2304, 147456, 114688, 8196, 6148, 264, 56] :=
  @splitRule 26 67107132 6 9 4 3 4 [2304, 147456, 114688, 8196, 6148, 264, 56] 40960 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1072 (by decide) (by decide) (by decide)) c1724

theorem c1726 : goal 26 67107132 6 11 4 3 4 [147456, 114688, 8196, 6148, 264, 56] :=
  @splitRule 26 67107132 6 10 4 3 4 [147456, 114688, 8196, 6148, 264, 56] 2304 (by decide +kernel) c1723 c1725

theorem c1727 : goal 26 67107132 6 12 5 4 4 [114688, 8196, 6148, 264, 56] :=
  @splitRule 26 67107132 6 11 5 4 4 [114688, 8196, 6148, 264, 56] 147456 (by decide +kernel) p1069 (expand (k' := 5) (z' := 4) (w' := 4) c1726 (by decide) (by decide) (by decide))

theorem c1728 : goal 26 67107132 6 13 6 5 4 [8196, 6148, 264, 56] :=
  @splitRule 26 67107132 6 12 6 5 4 [8196, 6148, 264, 56] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1721 (by decide) (by decide) (by decide)) c1727

theorem c1729 : goal 26 67107132 6 14 6 5 4 [6148, 264, 56] :=
  @splitRule 26 67107132 6 13 6 5 4 [6148, 264, 56] 8196 (by decide +kernel) c1717 c1728

theorem c1730 : goal 26 67107132 6 15 7 6 4 [264, 56] :=
  @splitRule 26 67107132 6 14 7 6 4 [264, 56] 6148 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c1714 (by decide) (by decide) (by decide)) c1729

theorem c1731 : goal 26 67107134 7 16 7 6 4 [264, 56, 7] :=
  @pairRule 26 67107134 6 15 7 6 4 [264, 56, 7] 1 2 (by decide) rfl c1730

theorem c1732 : goal 26 67077421 6 12 3 3 4 [1025, 264, 56, 7] :=
  @splitRule 26 67077421 6 11 3 3 4 [1025, 264, 56, 7] 98304 (by decide +kernel) p1076 (expand (k' := 3) (z' := 3) (w' := 4) p1077 (by decide) (by decide) (by decide))

theorem c1733 : goal 26 67093805 7 13 3 3 4 [49152, 1025, 264, 56, 7] :=
  @pairRule 26 67093805 6 12 3 3 4 [49152, 1025, 264, 56, 7] 14 15 (by decide) rfl c1732

theorem c1734 : goal 26 67093805 7 14 3 3 4 [1025, 264, 56, 7] :=
  @splitRule 26 67093805 7 13 3 3 4 [1025, 264, 56, 7] 49152 (by decide +kernel) p1075 c1733

theorem c1735 : goal 26 66993453 7 9 2 1 4 [525312, 4128, 264192, 131076, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 66993453 7 8 2 1 4 [525312, 4128, 264192, 131076, 14336, 1025, 264, 56, 7] 8448 (by decide +kernel) p1082 p1083

theorem c1736 : goal 26 66993453 7 10 2 2 4 [4128, 264192, 131076, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 66993453 7 9 2 2 4 [4128, 264192, 131076, 14336, 1025, 264, 56, 7] 525312 (by decide +kernel) p1081 (expand (k' := 2) (z' := 2) (w' := 4) c1735 (by decide) (by decide) (by decide))

theorem c1737 : goal 26 66993453 7 11 3 3 4 [264192, 131076, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 66993453 7 10 3 3 4 [264192, 131076, 14336, 1025, 264, 56, 7] 4128 (by decide +kernel) p1080 (expand (k' := 3) (z' := 3) (w' := 4) c1736 (by decide) (by decide) (by decide))

theorem c1738 : goal 26 66993453 7 12 3 3 4 [131076, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 66993453 7 11 3 3 4 [131076, 14336, 1025, 264, 56, 7] 264192 (by decide +kernel) p1079 c1737

theorem c1739 : goal 26 66993453 7 13 3 3 4 [14336, 1025, 264, 56, 7] :=
  @splitRule 26 66993453 7 12 3 3 4 [14336, 1025, 264, 56, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1078 (by decide) (by decide) (by decide)) c1738

theorem c1740 : goal 26 66714920 6 10 2 1 4 [526336, 1056, 114688, 14336, 264, 56] :=
  @splitRule 26 66714920 6 9 2 1 4 [526336, 1056, 114688, 14336, 264, 56] 1064960 (by decide +kernel) p1086 p1087

theorem c1741 : goal 26 66714920 6 11 2 1 4 [1056, 114688, 14336, 264, 56] :=
  @splitRule 26 66714920 6 10 2 1 4 [1056, 114688, 14336, 264, 56] 526336 (by decide +kernel) p1085 c1740

theorem c1742 : goal 26 66714920 6 12 2 2 4 [114688, 14336, 264, 56] :=
  @splitRule 26 66714920 6 11 2 2 4 [114688, 14336, 264, 56] 1056 (by decide +kernel) p1084 (expand (k' := 2) (z' := 2) (w' := 4) c1741 (by decide) (by decide) (by decide))

theorem c1743 : goal 26 66714921 7 12 2 2 4 [114688, 14336, 1025, 264, 56, 7] :=
  @pinRule 26 66714921 6 12 2 2 4 [114688, 14336, 1025, 264, 56, 7] 0 rfl c1742

theorem c1744 : goal 26 65404205 7 10 2 2 4 [2098176, 393220, 114688, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 65404205 7 9 2 2 4 [2098176, 393220, 114688, 14336, 1025, 264, 56, 7] 262176 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1089 (by decide) (by decide) (by decide)) p1090

theorem c1745 : goal 26 65404205 7 11 2 2 4 [393220, 114688, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 65404205 7 10 2 2 4 [393220, 114688, 14336, 1025, 264, 56, 7] 2098176 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1088 (by decide) (by decide) (by decide)) c1744

theorem c1746 : goal 26 67106061 7 10 3 3 4 [1703936, 393220, 114688, 14336, 1025, 264, 56, 7] :=
  @pinRule 26 67106061 6 10 3 3 4 [1703936, 393220, 114688, 14336, 1025, 264, 56, 7] 3 rfl c572

theorem c1747 : goal 26 67108141 7 9 3 2 4 [20480, 2080, 1703936, 393220, 114688, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 67108141 7 8 3 2 4 [20480, 2080, 1703936, 393220, 114688, 14336, 1025, 264, 56, 7] 262148 (by decide +kernel) p1092 p1093

theorem c1748 : goal 26 67108141 7 10 3 3 4 [2080, 1703936, 393220, 114688, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 67108141 7 9 3 3 4 [2080, 1703936, 393220, 114688, 14336, 1025, 264, 56, 7] 20480 (by decide +kernel) p1091 (expand (k' := 3) (z' := 3) (w' := 4) c1747 (by decide) (by decide) (by decide))

theorem c1749 : goal 26 67108141 7 11 3 3 4 [1703936, 393220, 114688, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 67108141 7 10 3 3 4 [1703936, 393220, 114688, 14336, 1025, 264, 56, 7] 2080 (by decide +kernel) c1746 c1748

theorem c1750 : goal 26 67108141 7 12 4 4 4 [393220, 114688, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 67108141 7 11 4 4 4 [393220, 114688, 14336, 1025, 264, 56, 7] 1703936 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c1745 (by decide) (by decide) (by decide)) c1749

theorem c1751 : goal 26 67108141 7 13 5 5 4 [114688, 14336, 1025, 264, 56, 7] :=
  @splitRule 26 67108141 7 12 5 5 4 [114688, 14336, 1025, 264, 56, 7] 393220 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c1743 (by decide) (by decide) (by decide)) c1750

theorem c1752 : goal 26 67108141 7 14 6 6 4 [14336, 1025, 264, 56, 7] :=
  @splitRule 26 67108141 7 13 6 6 4 [14336, 1025, 264, 56, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c1739 (by decide) (by decide) (by decide)) c1751

theorem c1753 : goal 26 67108141 7 15 7 7 4 [1025, 264, 56, 7] :=
  @splitRule 26 67108141 7 14 7 7 4 [1025, 264, 56, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 7) (w' := 4) c1734 (by decide) (by decide) (by decide)) c1752

theorem c1754 : goal 26 66848063 6 11 3 3 4 [18, 1025, 264, 56, 7] :=
  @splitRule 26 66848063 6 10 3 3 4 [18, 1025, 264, 56, 7] 256 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1095 (by decide) (by decide) (by decide)) p1096

theorem c1755 : goal 26 66979135 7 12 3 3 4 [393216, 18, 1025, 264, 56, 7] :=
  @pairRule 26 66979135 6 11 3 3 4 [393216, 18, 1025, 264, 56, 7] 17 18 (by decide) rfl c1754

theorem c1756 : goal 26 66979135 7 13 3 3 4 [18, 1025, 264, 56, 7] :=
  @splitRule 26 66979135 7 12 3 3 4 [18, 1025, 264, 56, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1094 (by decide) (by decide) (by decide)) c1755

theorem c1757 : goal 26 66913599 6 9 3 2 4 [65540, 851968, 18, 1025, 264, 56, 7] :=
  @splitRule 26 66913599 6 8 3 2 4 [65540, 851968, 18, 1025, 264, 56, 7] 288 (by decide +kernel) p1099 (expand (k' := 3) (z' := 2) (w' := 4) p1100 (by decide) (by decide) (by decide))

theorem c1758 : goal 26 66913599 6 10 3 2 4 [851968, 18, 1025, 264, 56, 7] :=
  @splitRule 26 66913599 6 9 3 2 4 [851968, 18, 1025, 264, 56, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1098 (by decide) (by decide) (by decide)) c1757

theorem c1759 : goal 26 66913599 6 11 4 3 4 [18, 1025, 264, 56, 7] :=
  @splitRule 26 66913599 6 10 4 3 4 [18, 1025, 264, 56, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1097 (by decide) (by decide) (by decide)) c1758

theorem c1760 : goal 26 66946367 7 12 4 3 4 [114688, 18, 1025, 264, 56, 7] :=
  @pairRule 26 66946367 6 11 4 3 4 [114688, 18, 1025, 264, 56, 7] 15 16 (by decide) rfl c1759

theorem c1761 : goal 26 66979135 6 9 3 2 4 [131076, 917504, 18, 1025, 264, 56, 7] :=
  @splitRule 26 66979135 6 8 3 2 4 [131076, 917504, 18, 1025, 264, 56, 7] 288 (by decide +kernel) p1102 (expand (k' := 3) (z' := 2) (w' := 4) p1103 (by decide) (by decide) (by decide))

theorem c1762 : goal 26 66979135 6 10 3 2 4 [917504, 18, 1025, 264, 56, 7] :=
  @splitRule 26 66979135 6 9 3 2 4 [917504, 18, 1025, 264, 56, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1101 (by decide) (by decide) (by decide)) c1761

theorem c1763 : goal 26 66979135 6 11 4 3 4 [18, 1025, 264, 56, 7] :=
  @splitRule 26 66979135 6 10 4 3 4 [18, 1025, 264, 56, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1097 (by decide) (by decide) (by decide)) c1762

theorem c1764 : goal 26 66995519 7 11 4 3 4 [147456, 114688, 18, 1025, 264, 56, 7] :=
  @pinRule 26 66995519 6 11 4 3 4 [147456, 114688, 18, 1025, 264, 56, 7] 14 rfl c1763

theorem c1765 : goal 26 67044671 5 9 4 3 4 [18, 1025, 264, 56, 7] :=
  @splitRule 26 67044671 5 8 4 3 4 [18, 1025, 264, 56, 7] 260 (by decide +kernel) p1104 (expand (k' := 4) (z' := 3) (w' := 4) p1105 (by decide) (by decide) (by decide))

theorem c1766 : goal 26 67061055 6 10 4 3 4 [147456, 18, 1025, 264, 56, 7] :=
  @pairRule 26 67061055 5 9 4 3 4 [147456, 18, 1025, 264, 56, 7] 14 17 (by decide) rfl c1765

theorem c1767 : goal 26 67093823 7 11 4 3 4 [98304, 147456, 114688, 18, 1025, 264, 56, 7] :=
  @pairRule 26 67093823 6 10 4 3 4 [98304, 147456, 114688, 18, 1025, 264, 56, 7] 15 16 (by decide) rfl c1766

theorem c1768 : goal 26 67093823 7 12 4 3 4 [147456, 114688, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67093823 7 11 4 3 4 [147456, 114688, 18, 1025, 264, 56, 7] 98304 (by decide +kernel) c1764 c1767

theorem c1769 : goal 26 67093823 7 13 4 3 4 [114688, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67093823 7 12 4 3 4 [114688, 18, 1025, 264, 56, 7] 147456 (by decide +kernel) c1760 c1768

theorem c1770 : goal 26 67093823 7 14 5 4 4 [18, 1025, 264, 56, 7] :=
  @splitRule 26 67093823 7 13 5 4 4 [18, 1025, 264, 56, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1756 (by decide) (by decide) (by decide)) c1769

theorem c1771 : goal 26 67044667 6 10 2 2 4 [66560, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67044667 6 9 2 2 4 [66560, 18, 1025, 264, 56, 7] 196608 (by decide +kernel) p1107 p1108

theorem c1772 : goal 26 67044667 6 11 2 2 4 [18, 1025, 264, 56, 7] :=
  @splitRule 26 67044667 6 10 2 2 4 [18, 1025, 264, 56, 7] 66560 (by decide +kernel) p1106 c1771

theorem c1773 : goal 26 67085631 6 9 4 2 4 [65538, 288, 40964, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67085631 6 8 4 2 4 [65538, 288, 40964, 18, 1025, 264, 56, 7] 131080 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p1111 (by decide) (by decide) (by decide)) p1112

theorem c1774 : goal 26 67085631 6 10 4 3 4 [288, 40964, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67085631 6 9 4 3 4 [288, 40964, 18, 1025, 264, 56, 7] 65538 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1110 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) c1773 (by decide) (by decide) (by decide))

theorem c1775 : goal 26 67085631 6 11 5 4 4 [40964, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67085631 6 10 5 4 4 [40964, 18, 1025, 264, 56, 7] 288 (by decide +kernel) p1109 (expand (k' := 5) (z' := 4) (w' := 4) c1774 (by decide) (by decide) (by decide))

theorem c1776 : goal 26 67085631 6 12 6 5 4 [18, 1025, 264, 56, 7] :=
  @splitRule 26 67085631 6 11 6 5 4 [18, 1025, 264, 56, 7] 40964 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1772 (by decide) (by decide) (by decide)) c1775

theorem c1777 : goal 26 67089727 7 13 6 5 4 [14336, 18, 1025, 264, 56, 7] :=
  @pairRule 26 67089727 6 12 6 5 4 [14336, 18, 1025, 264, 56, 7] 12 13 (by decide) rfl c1776

theorem c1778 : goal 26 67093527 5 11 4 3 4 [18, 1025, 7] :=
  @splitRule 26 67093527 5 10 4 3 4 [18, 1025, 7] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1113 (by decide) (by decide) (by decide)) p1114

theorem c1779 : goal 26 67095575 6 11 4 3 4 [18432, 14336, 18, 1025, 7] :=
  @pinRule 26 67095575 5 11 4 3 4 [18432, 14336, 18, 1025, 7] 11 rfl c1778

theorem c1780 : goal 26 67107863 6 12 5 3 4 [18432, 14336, 18, 1025, 7] :=
  @splitRule 26 67107863 6 11 5 3 4 [18432, 14336, 18, 1025, 7] 12288 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c1779 (by decide) (by decide) (by decide)) p1115

theorem c1781 : goal 26 67107871 7 12 5 3 4 [18432, 14336, 18, 1025, 264, 56, 7] :=
  @pinRule 26 67107871 6 12 5 3 4 [18432, 14336, 18, 1025, 264, 56, 7] 3 rfl c1780

theorem c1782 : goal 26 66979131 6 10 3 3 4 [288, 18, 1025, 264, 56, 7] :=
  @splitRule 26 66979131 6 9 3 3 4 [288, 18, 1025, 264, 56, 7] 8 (by decide +kernel) p1116 p1117

theorem c1783 : goal 26 67061055 6 9 2 2 4 [132096, 81924, 288, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67061055 6 8 2 2 4 [132096, 81924, 288, 18, 1025, 264, 56, 7] 16385 (by decide +kernel) p1119 p1120

theorem c1784 : goal 26 67061055 6 10 2 2 4 [81924, 288, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67061055 6 9 2 2 4 [81924, 288, 18, 1025, 264, 56, 7] 132096 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1118 (by decide) (by decide) (by decide)) c1783

theorem c1785 : goal 26 67061055 6 11 4 3 4 [288, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67061055 6 10 4 3 4 [288, 18, 1025, 264, 56, 7] 81924 (by decide +kernel) c1782 (expand (k' := 3) (z' := 2) (w' := 4) c1784 (by decide) (by decide) (by decide))

theorem c1786 : goal 26 67063103 7 11 4 3 4 [288, 18432, 14336, 18, 1025, 264, 56, 7] :=
  @pinRule 26 67063103 6 11 4 3 4 [288, 18432, 14336, 18, 1025, 264, 56, 7] 11 rfl c1785

theorem c1787 : goal 26 67024191 6 10 4 3 4 [45056, 288, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67024191 6 9 4 3 4 [45056, 288, 18, 1025, 264, 56, 7] 12 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1121 (by decide) (by decide) (by decide)) p1122

theorem c1788 : goal 26 67026239 7 10 4 3 4 [45056, 288, 18432, 14336, 18, 1025, 264, 56, 7] :=
  @pinRule 26 67026239 6 10 4 3 4 [45056, 288, 18432, 14336, 18, 1025, 264, 56, 7] 11 rfl c1787

theorem c1789 : goal 26 67108159 7 10 4 3 4 [81920, 45056, 288, 18432, 14336, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67108159 7 9 4 3 4 [81920, 45056, 288, 18432, 14336, 18, 1025, 264, 56, 7] 2056 (by decide +kernel) p1123 (expand (k' := 4) (z' := 3) (w' := 4) p1124 (by decide) (by decide) (by decide))

theorem c1790 : goal 26 67108159 7 11 4 3 4 [45056, 288, 18432, 14336, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67108159 7 10 4 3 4 [45056, 288, 18432, 14336, 18, 1025, 264, 56, 7] 81920 (by decide +kernel) c1788 c1789

theorem c1791 : goal 26 67108159 7 12 5 4 4 [288, 18432, 14336, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67108159 7 11 5 4 4 [288, 18432, 14336, 18, 1025, 264, 56, 7] 45056 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1786 (by decide) (by decide) (by decide)) c1790

theorem c1792 : goal 26 67108159 7 13 5 4 4 [18432, 14336, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67108159 7 12 5 4 4 [18432, 14336, 18, 1025, 264, 56, 7] 288 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1781 (by decide) (by decide) (by decide)) c1791

theorem c1793 : goal 26 67108159 7 14 6 5 4 [14336, 18, 1025, 264, 56, 7] :=
  @splitRule 26 67108159 7 13 6 5 4 [14336, 18, 1025, 264, 56, 7] 18432 (by decide +kernel) c1777 (expand (k' := 6) (z' := 5) (w' := 4) c1792 (by decide) (by decide) (by decide))

theorem c1794 : goal 26 67108159 7 15 7 6 4 [18, 1025, 264, 56, 7] :=
  @splitRule 26 67108159 7 14 7 6 4 [18, 1025, 264, 56, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c1770 (by decide) (by decide) (by decide)) c1793

theorem c1795 : goal 26 67108159 7 16 7 7 4 [1025, 264, 56, 7] :=
  @splitRule 26 67108159 7 15 7 7 4 [1025, 264, 56, 7] 18 (by decide +kernel) c1753 (expand (k' := 7) (z' := 7) (w' := 4) c1794 (by decide) (by decide) (by decide))

theorem c1796 : goal 26 67108159 7 17 7 7 4 [264, 56, 7] :=
  @splitRule 26 67108159 7 16 7 7 4 [264, 56, 7] 1025 (by decide +kernel) (expand (k' := 7) (z' := 7) (w' := 4) c1731 (by decide) (by decide) (by decide)) c1795

theorem c1797 : goal 26 67108223 8 17 7 7 4 [264, 192, 65, 56, 7] :=
  @pinRule 26 67108223 7 17 7 7 4 [264, 192, 65, 56, 7] 6 rfl c1796

theorem c1798 : goal 26 67077096 6 12 3 3 4 [640, 264, 192, 56] :=
  @splitRule 26 67077096 6 11 3 3 4 [640, 264, 192, 56] 98304 (by decide +kernel) p1126 (expand (k' := 3) (z' := 3) (w' := 4) p1127 (by decide) (by decide) (by decide))

theorem c1799 : goal 26 67093480 7 13 3 3 4 [49152, 640, 264, 192, 56] :=
  @pairRule 26 67093480 6 12 3 3 4 [49152, 640, 264, 192, 56] 14 15 (by decide) rfl c1798

end HHW.Budget.Joint.TightProof
