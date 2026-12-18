import HighAdjust261

/-! A path at positive squared imaginary height to an endpoint
with both marks nodal. The two inequalities are strict at the
real double root W < -A and survive at small positive height. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair.Data
variable (a : Data) {t : ℝ}

def sigma := a.rad-a.A
def bend := (a.A+a.B)*a.sigma-2*a.h
def target (t : ℝ) := t*a.bend+a.A*a.sigma
def route (t : ℝ) := {a with k := t, d := a.target t}

structure Narrow : Prop where
  width : 0 < a.sigma
  bend : a.A*a.sigma < a.bend
  left : 4*a.k*(a.A+a.B)*a.A*a.S (-a.A) < (a.target a.k)^2

theorem arrive (h : a.Good) (hn : a.Narrow) (ht : a.k ≤ t) :
    t*a.B^2 ≤ (a.route t).D := by
  have hr : 0 < a.rad := by have hx := hn.width;unfold sigma at hx;linarith only [hx,h.A]
  have he := mul_pos h.A hr
  have hu : 0 < t := (zero_lt_one.trans h.k).trans_le ht
  have hf : 0 < t*(a.A*a.B+a.B*a.rad+2*a.h) := by have := h.A;have := h.B;have := h.h;positivity
  have hh := mul_nonneg (sub_nonneg.mpr (h.k.le.trans ht)) he.le
  unfold rad at hf hh
  unfold D route target bend sigma rad;dsimp only
  linarith only [hf,hh,sq_nonneg a.B]

theorem route_good (h : a.Good) (hn : a.Narrow) (ht : a.k ≤ t) : (a.route t).Good := by
  have hu : 0 < t := (zero_lt_one.trans h.k).trans_le ht
  have hr := mul_pos h.A hn.width
  exact ⟨h.k.trans_le ht,h.A,h.B,h.h,add_pos (mul_pos hu (hr.trans hn.bend)) hr,
    (mul_pos hu (sq_pos_of_pos h.B)).trans_le (a.arrive h hn ht)⟩

theorem route_wall (h : a.Good) (hn : a.Narrow) (ht : a.k ≤ t) : (a.route t).Wall := by
  have hm : (a.route t).slack = 2*t*a.h := by
    unfold slack m rad route target bend sigma;dsimp only [rad];ring
  have hu : 0 < t := (zero_lt_one.trans h.k).trans_le ht
  refine ⟨?_,?_⟩
  · change 0 < a.rad;have hx := hn.width;unfold sigma at hx;linarith only [hx,h.A]
  rw [hm];change t*a.h < _
  linarith only [mul_pos hu h.h]

theorem route_left (h : a.Good) (hn : a.Narrow) (ht : a.k ≤ t) :
    4*t*(a.A+a.B)*a.A*a.S (-a.A) ≤ (a.target t)^2 := by
  have hk : 0 < a.k := zero_lt_one.trans h.k
  have hu : 0 < t := hk.trans_le ht
  have hv : (a.A*a.sigma)^2 ≤ a.k*t*a.bend^2 := by
    calc
      _ ≤ a.bend^2 := pow_le_pow_left₀ (mul_pos h.A hn.width).le hn.bend.le 2
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (by nlinarith only [h.k,ht])
  have hj : t*(a.target a.k)^2 ≤ a.k*(a.target t)^2 := by
    unfold target
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hv)]
  apply le_of_mul_le_mul_left _ hk
  linarith only [hj,mul_le_mul_of_nonneg_left hn.left.le hu.le]

theorem route_end (h : a.Good) (hn : a.Narrow) : ∃ t ≥ a.k, Nonfocal (a.route t).F := by
  let q := 4*(a.A+a.B)*a.B*a.S a.B
  let t := max a.k (q/a.B^4)
  have ht : a.k ≤ t := le_max_left _ _
  have hu : 0 < t := (zero_lt_one.trans h.k).trans_le ht
  have hq : q ≤ t*a.B^4 := (div_le_iff₀ (pow_pos h.B 4)).mp (le_max_right _ _)
  have hv := pow_le_pow_left₀ (mul_pos hu (sq_pos_of_pos h.B)).le (a.arrive h hn ht) 2
  refine ⟨t,ht,(a.route t).end_nodal (a.route_good h hn ht) (a.route_left h hn ht) ?_⟩
  change 4*t*(a.A+a.B)*a.B*a.S a.B ≤ _
  unfold q at hq
  linarith only [mul_le_mul_of_nonneg_left hq hu.le,hv]

theorem path_end (h : a.Good) (hn : a.Narrow) (hf : Free a.F) :
    ∃ f, Nonfocal f ∧ JoinedIn U a.F f := by
  have hc : Continuous (fun t => (a.route t).F) := by
    apply continuous_pi
    intro i;fin_cases i <;> simp [route,F,rect,P,Q,C,E,m,H,target] <;> fun_prop
  have he : a.route a.k = a.adjust (a.target a.k) := rfl
  have hg := a.route_good h hn le_rfl
  have hw := a.route_wall h hn le_rfl
  obtain ⟨t,ht,ht'⟩ := a.route_end h hn
  have hu : JoinedIn U a.F (a.route a.k).F := by
    rw [he] at hg hw ⊢
    exact a.center h hf hg hw hn.left.le
  refine ⟨_,ht',hu.trans (Twin.interval hc ht ?_)⟩
  intro s hs
  have hr := a.route_good h hn hs.1
  exact ((a.route s).free hr (nodal ((a.route s).nodeL hr (a.route_left h hn hs.1)))
    ((a.route s).wall hr (a.route_wall h hn hs.1))).1

end Chambers.Chart.Pair.Data
