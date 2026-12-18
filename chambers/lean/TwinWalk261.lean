import TwinSort261

/-! One chart for the conjugate root pair, and four for the real
triples. All are images of convex parameter domains. -/
open Set
noncomputable section
namespace Chambers.Twin
variable {v u i r x y B C : ℝ} {a : Pair}

def mix (x y t : ℝ) := (1-t)*x+t*y
theorem mix0 (x y : ℝ) : mix x y 0 = x := by simp [mix]
theorem mix1 (x y : ℝ) : mix x y 1 = y := by simp [mix]
theorem blend {t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc 0 1) : 0 < mix x y t := by
  rcases ht.1.eq_or_lt with hh|hh
  · rwa [←hh,mix0]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos hh hy)

theorem fraction {t : ℝ} (hx : x ∈ Ioo 0 1) (ht : t ∈ Icc 0 1) : mix x (1/2) t ∈ Ioo 0 1 := by
  refine ⟨blend hx.1 (by norm_num) ht,?_⟩
  have he := blend (sub_pos.mpr hx.2) (by norm_num : (0:ℝ) < 1/2) ht
  unfold mix at he ⊢
  linarith only [he]

theorem walk (v u r B C : ℝ → ℝ)
    (hv : Continuous v) (hu : Continuous u) (hr : Continuous r) (hB : Continuous B) (hC : Continuous C)
    (h : ∀ t ∈ Icc (0:ℝ) 1, (raw (v t) (u t) (r t) (B t) (C t)).Ready) :
    JoinedIn U (raw (v 0) (u 0) (r 0) (B 0) (C 0)).top (raw (v 1) (u 1) (r 1) (B 1) (C 1)).top := by
  let F := fun t => (raw (v t) (u t) (r t) (B t) (C t)).top
  have hc : ContinuousOn F (Icc 0 1) := by
    intro t ht
    have hn : u t ≠ 0 := right_ne_zero_of_mul (h t ht).1.1.ne'
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [F,raw,Pair.top,Pair.form,Pair.height] <;> fun_prop (disch := assumption)
  refine JoinedIn.ofLine hc rfl rfl ?_
  rintro _ ⟨t,ht,rfl⟩
  exact Pair.mem _ (h t ht) le_rfl

def small := (raw 1 (1/2) 0 0 1).top

theorem one (h : a.Ready) (hz : a.ρ = 0) (ha : angularTag a.top = 1) : JoinedIn U a.top small := by
  obtain ⟨v,u,r,B,C,hv,hu,hZ,hc,rfl⟩ := factor_one h hz ha
  let V := mix v 1
  let X := mix r 0
  let Y := mix B 0
  let Z := fun t => (Y t)^2/4 + mix (C-B^2/4) 1 t
  let A := fun t => mix (u/C) (1/2) t * Z t
  have hC := hu.trans hc
  have hh (t : ℝ) (ht : t ∈ Icc 0 1) : (raw (V t) (A t) (X t) (Y t) (Z t)).Ready := by
    have hj := fraction ⟨div_pos hu hC,(div_lt_one hC).mpr hc⟩ ht
    have hi := blend (show 0 < C-B^2/4 by linarith only [hZ]) zero_lt_one ht
    have he : (Y t)^2 < 4*Z t := by unfold Z; linarith only [hi]
    have he' : 0 < Z t := by linarith only [he,sq_nonneg (Y t)]
    exact one_ready (blend hv zero_lt_one ht) (mul_pos hj.1 he') he (mul_lt_of_lt_one_left he' hj.2)
  have hj := walk V A X Y Z (by unfold V mix; fun_prop) (by unfold A Z Y mix; fun_prop)
    (by unfold X mix; fun_prop) (by unfold Y mix; fun_prop) (by unfold Z Y mix; fun_prop) hh
  simpa [V,A,X,Y,Z,mix0,mix1,hC.ne',small] using hj

def outside (b : Bool) (x y s d : ℝ) := if b then y+d else s*x-d
def large (i : ℝ) (b : Bool) := (signed 1 1 i (outside b 1 2 (1/2) 1) 1 2).top

theorem outside_pos {d s : ℝ} (b : Bool) (hy : 0 < y) (hd : 0 < d) :
    y < outside b x y s d ∨ outside b x y s d*y < s*(x*y) := by
  cases b <;> simp [outside]
  · right; linarith only [mul_pos hd hy]
  exact Or.inl hd

theorem interpolate (hv : 0 < v) (hu : 0 < u) (hi : i^2 = 1) (hx : 0 < x) (hy : x < y)
    (hp : u < x*y) (b : Bool) {d : ℝ} (hd : 0 < d) (he : r = outside b x y (u/(x*y)) d) :
    JoinedIn U (signed v u i r x y).top (large i b) := by
  let V := mix v 1
  let X := mix x 1
  let Y := mix y 2
  let S := mix (u/(x*y)) (1/2)
  let D := mix d 1
  let A := fun t => S t * (X t*Y t)
  let Z := fun t => outside b (X t) (Y t) (S t) (D t)
  have hxy := hu.trans hp
  have ht (t : ℝ) (ht : t ∈ Icc 0 1) : (signed (V t) (A t) i (Z t) (X t) (Y t)).Ready := by
    have hx' : 0 < X t := blend hx zero_lt_one ht
    have hlt : X t < Y t := by
      have hh := blend (sub_pos.mpr hy) zero_lt_one ht
      unfold mix at hh
      unfold X Y mix; linarith only [hh]
    have hpos := mul_pos hx' (hx'.trans hlt)
    have hs : S t ∈ Ioo 0 1 := fraction ⟨div_pos hu hxy,(div_lt_one hxy).mpr hp⟩ ht
    exact sector_ready (blend hv zero_lt_one ht) (mul_pos hs.1 hpos) hi hx' hlt
      (mul_lt_of_lt_one_left hpos hs.2) (outside_pos b (hx'.trans hlt) (blend hd zero_lt_one ht))
  have hc : Continuous Z := by cases b <;> simp [Z,outside,X,Y,S,D,mix] <;> fun_prop
  have hj := walk V A (fun t => i*Z t) (fun t => i*X t+i*Y t) (fun t => i*X t*(i*Y t))
    (by unfold V mix; fun_prop) (by unfold A X Y S mix; fun_prop)
    (continuous_const.mul hc) (by unfold X Y mix; fun_prop) (by unfold X Y mix; fun_prop) ht
  have hu' : A 0 = u := by simp [A,X,Y,S,mix0,hxy.ne']
  have ht' : A 1 = 1 := by norm_num [A,X,Y,S,mix1]
  simpa only [large,signed,real,V,X,Y,Z,S,D,mix0,mix1,hu',ht',←he] using hj

theorem three (h : a.Ready) (hz : a.ρ = 0) (ha : angularTag a.top = 3) :
    ∃ i b, i^2 = 1 ∧ JoinedIn U a.top (large i b) := by
  obtain ⟨v,u,i,hv,hu,hi,r,x,y,rfl,hx,hy,hp,hr|hr⟩ := sector_of_three h hz ha
  · exact ⟨i,true,hi,interpolate hv hu hi hx hy hp true (sub_pos.mpr hr) (by simp [outside])⟩
  have hh : r < u/(x*y)*x := by
    rw [show u/(x*y)*x = u/y by field_simp [hx.ne',(hx.trans hy).ne']]
    exact (lt_div_iff₀ (hx.trans hy)).mpr hr
  exact ⟨i,false,hi,interpolate hv hu hi hx hy hp false (sub_pos.mpr hh) (by simp [outside])⟩

end Chambers.Twin
