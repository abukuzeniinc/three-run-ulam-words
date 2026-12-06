# 研究002・奇数中央長には正の共通周期がない
2026年11月28日（日本時間）。Lean 4.19.0／mathlib v4.19.0。展開先で lake exe cache get、lake build。今回のビルドと公理出力は odd-period-build.log。

OddPeriod.lean の odd_middle_no_positive_period。中央の1の個数 m が3以上の奇数なら、全ての a,b≥0 について isUlam(0^a 1^m 0^(b+p)) = isUlam(0^a 1^m 0^b) を満たす正整数 p は存在しない。左右対称性により左端についても同じ。片端空を含む全域の主張。既に検証済みの偶数中央長の結果と合わせて、m≥2 での正の共通周期の有無が決まる。

境界の two-block 判定から、正周期は m 以上の最小2冪 P の倍数に限る（ExactPeriod.lean の rightPeriod_dvd）。m≥5 では、おもちのM10の構成を形式化し、任意の正の P の倍数 q について、左端2個・右端0個の語は採択、右端q個に変更すると不採択と示した。中央切断数は q の直前の四つのマスクの下位ビットから計算する。

m=3 では別の証明を得た。左右とも偶数の座標に制限すると、T(2a,2b)=[(a+1) AND (b+1)=0] になる（middle_three_even_formula）。切断の漸化式を2つずつまとめると Pascal の XOR 再帰、両軸は交互になる。この閉形式から任意の周期候補 p=4q>0 に対し、左端を p−2、右端を0とpとした語で採否が分かれる。m=3 を含む全奇数での正周期不在をこの二経路で閉じた。

最終定理は propext、Classical.choice、Quot.sound のみ。独自公理・未証明箇所・native_decide なし。M10の紙上の範囲は m≥5 の全周期排除と m=3 の周期4排除で、m=3 の全周期排除は今回追加。先行性は未確定。今回の限定検索では同じ奇数の一般定理や m=3 の偶数両端式は特定できなかった。独立再ビルドと原稿への収録判断は継続。研究001の既存有限上限は従前の日誌参照。
https://drive.google.com/file/d/1hup9dFPwAAPPRrTcKp7Ho6eyTnhNGCyC/view
