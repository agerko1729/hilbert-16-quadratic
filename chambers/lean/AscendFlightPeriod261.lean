/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendFlightRadius261

/-! Periods in physical time. A cubic primitive of the first velocity
pays for the squared speed in the strip. Only the ordinate variation
there is required. Outside, the clock already controls physical time. -/
open Set Filter FourCycles FourCycles.Saddle
open ChamberFlightRadius (euclid euclid_sq)
open scoped Topology
noncomputable section
namespace ChamberFlightPeriod
variable {p : Params} {L : Loop p.field} {d : TwoArcs p L} {ε x y δ v K B t : ℝ}

def potential (p : Params) (z : Plane) :=
  p.q*z.1^3/3 + (1-p.A+z.2)*z.1^2/2 + (p.C*z.2^2+p.e*z.2+p.j)*z.1

def offset (p : Params) (z : Plane) :=
  (p.field.eval z).2 - (z.1^2/2+(2*p.C*z.2+p.e)*z.1)

theorem power (L : Loop p.field) (s : ℝ) :
    HasDerivAt (fun u => potential p (L.z u))
      (euclid (p.field.eval (L.z s))^2 - offset p (L.z s)*(p.field.eval (L.z s)).2) s := by
  have hx : HasDerivAt (fun x => (L.z x).1) (p.field.eval (L.z s)).1 s := (L.ode s).fst
  have hy : HasDerivAt (fun x => (L.z x).2) (p.field.eval (L.z s)).2 s := (L.ode s).snd
  have hu := (((hx.pow 3).const_mul p.q).div_const 3).add
    (((hy.const_add (1-p.A)).mul (hx.pow 2)).div_const 2)
  have hv := ((((hy.pow 2).const_mul p.C).add (hy.const_mul p.e)).add_const p.j).mul hx
  refine (hu.add hv).congr_deriv ?_
  rw [euclid_sq,offset,p.field_eval]
  dsimp
  ring

private theorem compare (z : d.Arc ε) {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hx : d.lo ≤ x) (hxy : x≤y) (hy : y≤d.hi)
    (hk : ∀ u∈Ioo x y, 0 ≤ f' (z.τ u)) : ε*f (z.τ x) ≤ ε*f (z.τ y) := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hi : Ioo x y ⊆ Ioo d.lo d.hi := Ioo_subset_Ioo hx hy
  have hd (u : ℝ) (hu : u∈Ioo x y) :
      HasDerivAt (fun w => ε*f (z.τ w)) (ε*(f' (z.τ u)*(d.dy (z.τ u))⁻¹)) u :=
    ((hf _).comp u (z.deriv (hi hu))).const_mul ε
  have ha : MonotoneOn (fun w => ε*f (z.τ w)) (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
      ((hcont.comp_continuousOn (z.cont.mono (Icc_subset_Icc hx hy))).const_mul ε)
    · rw [interior_Icc]
      exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro u hu
    change 0 ≤ deriv (fun w => ε*f (z.τ w)) u
    rw [(hd u hu).deriv,mul_left_comm,←div_eq_mul_inv]
    exact mul_nonneg (hk u hu) ((div_pos_iff.mpr (mul_pos_iff.mp (z.sign _ (hi hu)))).le)
  exact ha (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

private theorem outside (hp : p.saddleRange) (z : d.Arc ε)
    (hx : d.lo ≤ x) (hxy : x≤y) (hy : y≤d.hi) {σ : ℝ}
    (hk : ∀ u∈Ioo x y, t ≤ σ*p.h u) :
    t*(ε*(z.τ y-z.τ x)) ≤ σ*ε*(d.clock (z.τ y)-d.clock (z.τ x)) := by
  have hd (s : ℝ) : HasDerivAt (fun u => σ*d.clock u - t*u) (σ*p.h (d.y s)-t) s := by
    simpa only [mul_one,id_eq] using
      ((d.clock_deriv hp.2.2.2 s).const_mul σ).fun_sub ((hasDerivAt_id s).const_mul t)
  have h := compare z hd hx hxy hy (by
    intro u hu
    rw [z.ordinate u ⟨hx.trans hu.1.le,hu.2.le.trans hy⟩]
    exact sub_nonneg.mpr (hk u hu))
  linarith only [h]

def strip (p : Params) (Γ : Orbit) (δ v B K : ℝ) : Prop :=
  ∀ z ∈ Γ, |z.2-p.A|≤δ → v ≤ euclid (p.field.eval z) ∧
      |potential p z|≤B ∧ |offset p z|≤K

private theorem inside (z : d.Arc ε) (hh : strip p (range L.z) δ v B K) (hv : 0<v)
    (hx : d.lo ≤ x) (hxy : x≤y) (hy : y≤d.hi)
    (hx' : p.A-δ ≤ x) (hy' : y ≤ p.A+δ) :
    v^2*(ε*(z.τ y-z.τ x)) ≤ 2*B+2*K*δ := by
  have tests (u : ℝ) (hu : u∈Icc x y) := hh _ (mem_range_self (z.τ u))
    (show |(L.z (z.τ u)).2-p.A| ≤ δ by
      rw [show (L.z (z.τ u)).2=u from z.ordinate u ⟨hx.trans hu.1,hu.2.trans hy⟩,abs_le]
      exact ⟨by linarith only [hx',hu.1],by linarith only [hy',hu.2]⟩)
  have hd (s : ℝ) : HasDerivAt (fun u => potential p (L.z u)+K*ε*d.y u-v^2*u)
      (euclid (p.field.eval (L.z s))^2 + (K*ε-offset p (L.z s))*d.dy s-v^2) s := by
    refine (((power L s).add ((d.y_deriv s).const_mul (K*ε))).sub ((hasDerivAt_id s).const_mul (v^2))).congr_deriv ?_
    unfold TwoArcs.dy; ring
  have he : ε=1 ∨ ε= -1 := sq_eq_one_iff.mp z.unit
  have h := compare z hd hx hxy hy (by
    intro u hu
    obtain ⟨hs,_,ho⟩ := tests u (Ioo_subset_Icc_self hu)
    have hv' := (sq_le_sq₀ hv.le (hv.le.trans hs)).mpr hs
    have hyz := z.sign u ⟨hx.trans_lt hu.1,hu.2.trans_le hy⟩
    suffices 0 ≤ (K*ε-offset p (L.z (z.τ u)))*d.dy (z.τ u) by linarith only [hv',this]
    rcases he with rfl|rfl
    · rw [mul_one]
      rw [one_mul] at hyz
      exact mul_nonneg (sub_nonneg.mpr (abs_le.mp ho).2) hyz.le
    rw [mul_neg_one]
    rw [neg_one_mul] at hyz
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (abs_le.mp ho).1) (neg_nonneg.mp hyz.le))
  have hl := tests x (left_mem_Icc.mpr hxy)
  have hr := tests y (right_mem_Icc.mpr hxy)
  have hh' : K*(y-x) ≤ 2*K*δ := by
    have hh : y-x ≤ 2*δ := by linarith only [hx',hy']
    have hk := (abs_nonneg _).trans hl.2.2
    linarith only [mul_le_mul_of_nonneg_left hh hk]
  rw [z.ordinate x ⟨hx,hxy.trans hy⟩,z.ordinate y ⟨hx.trans hxy,hy⟩] at h
  rcases he with rfl|rfl
  · linarith only [h,hh',(abs_le.mp hr.2.1).2,(abs_le.mp hl.2.1).1]
  linarith only [h,hh',(abs_le.mp hr.2.1).1,(abs_le.mp hl.2.1).2]


theorem damping (p : Params) (hy : 0<y) : |y-p.A| ≤ |p.h y| := by
  rw [Params.h,abs_div,abs_mul,abs_of_pos hy,abs_of_pos (by linarith : 0 < 1+y),le_div_iff₀ hy]
  linarith only [abs_nonneg (y-p.A)]

def sides (d : TwoArcs p L) (δ t : ℝ) : Prop :=
  ∀ y ∈ Icc d.lo d.hi, δ ≤ |y-p.A| → t ≤ |p.h y|

private theorem arc (hp : p.saddleRange) (z : d.Arc ε)
    (hh : strip p (range L.z) δ v B K) (hv : 0<v) (hδ : 0≤δ)
    (hf : sides d δ t) (ht : 0<t) :
    ε*(z.τ d.hi-z.τ d.lo) ≤ (2*B+2*K*δ)/v^2 +
      ε*(d.clock (z.τ d.lo) + d.clock (z.τ d.hi) - 2*d.clock (z.τ p.A))/t := by
  let l := max d.lo (p.A-δ)
  let r := min d.hi (p.A+δ)
  have hl : d.lo ≤ l := le_max_left _ _
  have hl' : l ≤ p.A := max_le d.middle.1.le (sub_le_self _ hδ)
  have hr' : p.A ≤ r := le_min d.middle.2.le (le_add_of_nonneg_right hδ)
  have hr : r ≤ d.hi := min_le_left _ _
  have hc := inside z hh hv hl (hl'.trans hr') hr (le_max_right _ _) (min_le_right _ _)
  have neg {u : ℝ} (h₁ : d.lo ≤ u) (h₂ : u ≤ p.A) : p.h u ≤ 0 := by
    have hpos : 0 < u := (d.pos d.a).trans_le h₁
    unfold Params.h
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂)
      (by positivity)) hpos.le
  have pos {u : ℝ} (h₂ : p.A ≤ u) : 0 ≤ p.h u := by
    have hpos : 0 < u := hp.1.trans_le h₂
    unfold Params.h
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr h₂) (by positivity)) hpos.le
  have h₁ := outside hp z (σ := -1) (t := t) le_rfl hl (hl'.trans d.middle.2.le) (by
    intro u hu
    rw [neg_one_mul,←abs_of_nonpos (neg hu.1.le (hu.2.le.trans hl'))]
    refine hf _ ⟨hu.1.le,hu.2.le.trans (hl'.trans d.middle.2.le)⟩ ?_
    have h := (lt_max_iff.mp hu.2).resolve_left hu.1.not_gt
    linarith only [h,neg_le_abs (u-p.A)])
  have h₂ := outside hp z (σ := -1) (t := 0) hl hl' d.middle.2.le (by
    intro u hu
    rw [neg_one_mul]
    exact neg_nonneg.mpr (neg (hl.trans hu.1.le) hu.2.le))
  have h₃ := outside hp z (σ := 1) (t := 0) d.middle.1.le hr' hr (by
    intro u hu
    rw [one_mul]
    exact pos hu.1.le)
  have h₄ := outside hp z (σ := 1) (t := t) (d.middle.1.le.trans hr') hr le_rfl (by
    intro u hu
    rw [one_mul,←abs_of_nonneg (pos (hr'.trans hu.1.le))]
    refine hf _ ⟨d.middle.1.le.trans (hr'.trans hu.1.le),hu.2.le⟩ ?_
    have h := (min_lt_iff.mp hu.1).resolve_left hu.2.not_gt
    linarith only [h,le_abs_self (u-p.A)])
  have hsum : ε*(z.τ l-z.τ d.lo+z.τ d.hi-z.τ r) ≤
      ε*(d.clock (z.τ d.lo) + d.clock (z.τ d.hi) - 2*d.clock (z.τ p.A))/t := by
    apply (le_div_iff₀ ht).mpr
    linarith only [h₁,h₂,h₃,h₄]
  have hin : ε*(z.τ r-z.τ l) ≤ (2*B+2*K*δ)/v^2 :=
    (le_div_iff₀ (sq_pos_of_pos hv)).mpr (by linarith only [hc])
  linarith only [hsum,hin]

theorem duration_sum (hp : p.saddleRange) (d : TwoArcs p L) :
    (d.paired hp).e.duration+(d.paired hp).i.duration =
      d.clock d.a - d.clock d.c + 2*d.clock (d.fallTime p.A) - 2*d.clock (d.riseTime p.A) := by
  have hl : left p (d.inner hp).h = d.lo := left_inv p hp (d.pos d.a) d.middle.1.le
  have hr : right p (d.outer hp).h = d.hi := right_inv p hp d.middle.2.le
  change ((d.outer hp).flight hp.2.2.2).duration + ((d.inner hp).flight hp.2.2.2).duration = _
  rw [TwoArcs.Wing.duration,TwoArcs.Wing.duration,hr,hl,d.rise_end.1,d.rise_end.2,d.fall_end.1,d.fall_end.2]
  ring

/-- The bound outside the strip uses just the sum of the actual
matched durations. No lower speed bound there is required. -/
theorem physical (hp : p.saddleRange) (d : TwoArcs p L)
    (hh : strip p (range L.z) δ v B K) (hv : 0<v) (hδ : 0≤δ)
    (hf : sides d δ t) (ht : 0<t) :
    d.c-d.a ≤ (4*B+4*K*δ)/v^2 + ((d.paired hp).e.duration+(d.paired hp).i.duration)/t := by
  have h := arc hp d.up hh hv hδ hf ht
  have g := arc hp d.down hh hv hδ hf ht
  simp only [one_mul,neg_one_mul,TwoArcs.up,TwoArcs.down] at h g
  rw [d.rise_end.1,d.rise_end.2] at h
  rw [d.fall_end.1,d.fall_end.2] at g
  rw [duration_sum hp d]
  simp only [div_eq_mul_inv] at h g ⊢
  linarith only [h,g]


def potentialBound (p : Params) (X Y : ℝ) :=
  |p.q| * X^3/3 + (|1-p.A|+Y)*X^2/2 + (|p.C| * Y^2+|p.e| * Y+|p.j|)*X

def offsetBound (p : Params) (X Y : ℝ) :=
  X*Y+|p.A*p.t| + X^2/2 + (2*|p.C| * Y+|p.e|)*X

theorem bounded {z : Plane} {X Y : ℝ} (hx : |z.1| ≤ X) (hy : |z.2| ≤ Y) :
    |potential p z| ≤ potentialBound p X Y ∧ |offset p z| ≤ offsetBound p X Y := by
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  have hY : 0 ≤ Y := (abs_nonneg _).trans hy
  have hq₁ : |p.q*z.1^3/3| ≤ |p.q| * X^3/3 := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
    gcongr
  have hq₂ : |(1-p.A+z.2)*z.1^2/2| ≤ (|1-p.A|+Y)*X^2/2 := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    linarith only [abs_add_le (1-p.A) z.2,hy]
  have hq₃ : |(p.C*z.2^2+p.e*z.2+p.j)*z.1| ≤ (|p.C| * Y^2+|p.e| * Y+|p.j|)*X := by
    rw [abs_mul]
    gcongr
    calc
      _ ≤ |p.C*z.2^2+p.e*z.2|+|p.j| := abs_add_le _ _
      _ ≤ |p.C*z.2^2|+|p.e*z.2|+|p.j| := add_le_add_left (abs_add_le _ _) _
      _ ≤ _ := by rw [abs_mul,abs_pow,abs_mul]; gcongr
  constructor
  · unfold potential potentialBound
    linarith only [hq₁,hq₂,hq₃,abs_add_le (p.q*z.1^3/3) ((1-p.A+z.2)*z.1^2/2),
      abs_add_le (p.q*z.1^3/3+(1-p.A+z.2)*z.1^2/2) ((p.C*z.2^2+p.e*z.2+p.j)*z.1)]
  have h₁ : |(p.field.eval z).2| ≤ X*Y+|p.A*p.t| := by
    simp only [p.field_eval,div_eq_mul_inv,Params.t]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    gcongr
  have h₂ : |z.1^2/2| ≤ X^2/2 := by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  have h₃ : |(2*p.C*z.2+p.e)*z.1| ≤ (2*|p.C| * Y+|p.e|)*X := by
    rw [abs_mul]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  unfold offset offsetBound
  linarith only [h₁,h₂,h₃,abs_add_le (z.1^2/2) ((2*p.C*z.2+p.e)*z.1),
    abs_sub (p.field.eval z).2 (z.1^2/2+(2*p.C*z.2+p.e)*z.1)]

def periodBound (p : Params) (X δ v t T : ℝ) :=
  (4*potentialBound p X (p.A+δ) + 4*offsetBound p X (p.A+δ)*δ)/v^2 + 2*T/t

theorem rectangle (hp : p.saddleRange) (d : TwoArcs p L) {T X : ℝ}
    (hh : ∀ z∈range L.z, |z.2-p.A| ≤ δ → |z.1| ≤ X ∧ v ≤ euclid (p.field.eval z))
    (hv : 0<v) (hδ : 0≤δ) (hf : sides d δ t) (ht : 0<t)
    (hT : max (d.paired hp).i.duration (d.paired hp).e.duration ≤ T) :
    d.c-d.a ≤ periodBound p X δ v t T := by
  have hs : strip p (range L.z) δ v (potentialBound p X (p.A+δ))
      (offsetBound p X (p.A+δ)) := by
    rintro z hz h
    obtain ⟨hx,he⟩ := hh z hz h
    have hy : |z.2| ≤ p.A+δ := by
      have h' := abs_le.mp h
      rw [abs_le]
      constructor <;> linarith only [h'.1,h'.2,hp.1]
    exact ⟨he,bounded hx hy⟩
  refine (physical hp d hs hv hδ hf ht).trans ?_
  unfold periodBound
  gcongr
  linarith only [(max_le_iff.mp hT).1,(max_le_iff.mp hT).2]

/-- The damping threshold outside the strip may always be δ. -/
theorem period (hp : p.saddleRange) (d : TwoArcs p L) {T X : ℝ}
    (hh : ∀ z∈range L.z, |z.2-p.A| ≤ δ → |z.1| ≤ X ∧ v ≤ euclid (p.field.eval z))
    (hv : 0<v) (hδ : 0<δ) (hT : max (d.paired hp).i.duration (d.paired hp).e.duration ≤ T) :
    d.c-d.a ≤ periodBound p X δ v δ T := by
  have hf : sides d δ δ := fun y hy h => h.trans (damping p ((d.pos d.a).trans_le hy.1))
  exact rectangle hp d hh hv hδ.le hf hδ hT


/-! The speed threshold in the strip can be produced from the same
two data as in the one-wing estimates, namely separation from the
mark and a linear lower modulus for the nullcline function. -/

def slopeBound (p : Params) (X a b : ℝ) :=
  |p.q| * (X+|p.A*p.t|/a) + |1-p.A| + b

def speedDen (p : Params) (m : Plane) (X a b s : ℝ) :=
  1/a + (1+|m.1|/a) * ((1+slopeBound p X a b/a)/s)

theorem speedDen_pos {m : Plane} {X a b s : ℝ} (hX : 0 ≤ X) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    0 < speedDen p m X a b s := by
  unfold speedDen slopeBound; positivity

theorem speed {m z : Plane} (hm : p.field.eval m=0) {X a b s : ℝ}
    (hx : |z.1| ≤ X) (hy : z.2∈Icc a b) (ha : 0<a) (hs : 0<s)
    (hr : s*|z.2-m.2| ≤ |p.R z.2|) :
    |z.1-m.1|+|z.2-m.2| ≤ speedDen p m X a b s * euclid (p.field.eval z) := by
  let V := euclid (p.field.eval z)
  let P := (p.field.eval z).1
  let Q := (p.field.eval z).2
  let w := p.xNull z.2
  have hV : 0 ≤ V := ChamberFlightRadius.euclid_nonneg _
  have hX := (abs_nonneg _).trans hx
  have hz := ha.trans_le hy.1
  have hb := hz.trans_le hy.2
  have hK : 0 ≤ slopeBound p X a b := by unfold slopeBound; positivity
  have hP : |P| ≤ V := by
    apply (sq_le_sq₀ (abs_nonneg _) hV).mp
    rw [sq_abs,show V^2 = P^2+Q^2 from euclid_sq _]
    linarith only [sq_nonneg Q]
  have hQ : |Q| ≤ V := by
    apply (sq_le_sq₀ (abs_nonneg _) hV).mp
    rw [sq_abs,show V^2 = P^2+Q^2 from euclid_sq _]
    linarith only [sq_nonneg P]
  have hw : w*z.2 = -p.A*p.t := by unfold w; rw [p.xNull_eq,div_mul_cancel₀ _ hz.ne']
  have hw' : |w| ≤ |p.A*p.t|/a := by
    unfold w
    rw [p.xNull_eq,neg_mul,abs_div,abs_neg,abs_of_pos hz]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ha hy.1
  have hv : z.1-w=Q/z.2 := by
    apply (eq_div_iff hz.ne').mpr
    change _=(p.field.eval z).2
    rw [p.field_eval]
    change (z.1-w)*z.2=z.1*z.2+p.A*p.t
    linarith only [hw]
  have hv' : |z.1-w| ≤ V/a := by
    rw [hv,abs_div,abs_of_pos hz]
    exact div_le_div₀ hV hQ ha hy.1
  have hR : |p.R z.2| ≤ (1+slopeBound p X a b/a)*V := by
    let k := p.q*(z.1+w)+1-p.A+z.2
    have he : p.R z.2 = P-k*(z.1-w) := by
      unfold P; rw [p.field_eval]
      dsimp [w,k,Params.R]
      ring
    have hk : |k| ≤ slopeBound p X a b := by
      unfold k slopeBound
      have he : |p.q*(z.1+w)| ≤ |p.q| * (X+|p.A*p.t|/a) := by
        rw [abs_mul]; gcongr
        linarith only [abs_add_le z.1 w,hx,hw']
      rw [show p.q*(z.1+w)+1-p.A+z.2=p.q*(z.1+w)+(1-p.A)+z.2 by ring]
      linarith only [abs_add_le (p.q*(z.1+w)) (1-p.A),
        abs_add_le (p.q*(z.1+w)+(1-p.A)) z.2,he,hy.2,abs_of_pos hz]
    rw [he]
    calc
      _ ≤ |P| + |k*(z.1-w)| := abs_sub _ _
      _ ≤ V + slopeBound p X a b * (V/a) := by
        rw [abs_mul]; exact add_le_add hP (mul_le_mul hk hv' (abs_nonneg _) hK)
      _ = _ := by ring
  have hY : |z.2-m.2| ≤ ((1+slopeBound p X a b/a)/s)*V := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm]
    exact hr.trans hR
  have hm' : m.1*m.2+p.A*p.t=0 := by
    have h := congrArg Prod.snd hm
    rw [p.field_eval] at h
    exact h
  have hm'' : w-m.1= -m.1*(z.2-m.2)/z.2 := by
    apply (eq_div_iff hz.ne').mpr
    linarith only [hw,hm']
  have hx' : |w-m.1| ≤ |m.1|/a * |z.2-m.2| := by
    rw [hm'',abs_div,abs_mul,abs_neg,abs_of_pos hz,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) ha hy.1
  unfold speedDen
  change _ ≤ (1/a + (1+|m.1|/a)*((1+slopeBound p X a b/a)/s))*V
  have he := mul_le_mul_of_nonneg_left hY (show 0 ≤ 1+|m.1|/a by positivity)
  simp only [div_eq_mul_inv] at he hv' hx' ⊢
  linarith only [he,hv',hx',abs_sub_le z.1 w m.1]

theorem separated (hp : p.saddleRange) (d : TwoArcs p L) {T X s r : ℝ} {m : Plane}
    (hm : p.field.eval m=0) (hX : 0≤X) (hr : 0<r) (hs : 0<s) (hδ : 0<δ) (hA : δ<p.A)
    (hx : ∀ z∈range L.z, |z.2-p.A| ≤ δ → |z.1| ≤ X ∧ r ≤ |z.1-m.1|+|z.2-m.2|)
    (hR : ∀ y∈Icc (p.A-δ) (p.A+δ), s*|y-m.2| ≤ |p.R y|)
    (hT : max (d.paired hp).i.duration (d.paired hp).e.duration ≤ T) :
    d.c-d.a ≤ periodBound p X δ (r/speedDen p m X (p.A-δ) (p.A+δ) s) δ T := by
  have ha := sub_pos.mpr hA
  have hb := add_pos hp.1 hδ
  have hv := speedDen_pos (m := m) (p := p) hX ha hb hs
  refine period hp d ?_ (div_pos hr hv) hδ hT
  intro z hz h
  obtain ⟨h₁,h₂⟩ := hx z hz h
  have hy : z.2∈Icc (p.A-δ) (p.A+δ) := by
    rw [abs_le] at h
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  refine ⟨h₁,(div_le_iff₀ hv).mpr ?_⟩
  rw [mul_comm]
  exact h₂.trans (speed hm h₁ hy ha hs (hR _ hy))


/-- This quotient by the marked root is regular even at y=m.2. -/
def cubic (p : Params) (m : Plane) (y : ℝ) :=
  p.C*(y^3+y^2*m.2+y*m.2^2+m.2^3) + p.e*(y^2+y*m.2+m.2^2) +
    (p.j-p.A*p.t)*(y+m.2) + (p.A-1)*(p.A*p.t)

private theorem marked {m : Plane} (hm : p.field.eval m=0) (h₀ : m.2≠0) :
    p.xNull m.2=m.1 ∧ p.R m.2=0 := by
  have h₁ := congrArg Prod.fst hm
  have h₂ := congrArg Prod.snd hm
  rw [p.field_eval] at h₁ h₂
  change m.1*m.2+p.A*p.t=0 at h₂
  have he : p.xNull m.2=m.1 := by rw [p.xNull_eq,div_eq_iff h₀]; linarith only [h₂]
  refine ⟨he,?_⟩
  rw [Params.R,he]
  exact h₁

theorem cubic_eq {m : Plane} (hm : p.field.eval m=0) (h₀ : m.2≠0) (hy : y≠0) :
    y^2*p.R y=(y-m.2)*cubic p m y := by
  have he (u : ℝ) (h : u ≠ 0) :
      u^2*p.R u=p.C*u^4+p.e*u^3+(p.j-p.A*p.t)*u^2+(p.A-1)*(p.A*p.t)*u+p.q*(p.A*p.t)^2 := by
    rw [p.R_expand h]
    field_simp; ring
  have hh := he _ h₀
  rw [(marked hm h₀).2,mul_zero] at hh
  rw [he y hy]
  unfold cubic
  linear_combination -hh

theorem cubic_mark {m : Plane} (hm : p.field.eval m=0) :
    cubic p m m.2 = -m.2*p.field.det m := by
  have h₁ := congrArg Prod.fst hm
  have h₂ := congrArg Prod.snd hm
  rw [p.field_eval] at h₁ h₂
  change p.q*m.1^2+(1-p.A+m.2)*m.1+p.C*m.2^2+p.e*m.2+p.j=0 at h₁
  change m.1*m.2+p.A*p.t=0 at h₂
  unfold cubic
  rw [show p.A*p.t = -(m.1*m.2) by linarith only [h₂]]
  dsimp [Field.det,Poly.dx,Poly.dy,Params.field]
  linear_combination 2*m.2*h₁

theorem cubic_nonzero {m : Plane} (hm : p.field.eval m=0) (h₀ : m.2≠0)
    (hd : p.field.det m ≠ 0) (hy : y≠0) (hz : p.R y=0 → y=m.2) : cubic p m y ≠ 0 := by
  intro h
  have hh := cubic_eq hm h₀ hy
  rw [h,mul_zero] at hh
  have := hz ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 hy))
  rw [this,cubic_mark hm] at h
  exact mul_ne_zero (neg_ne_zero.mpr h₀) hd h

theorem scalar_modulus {m : Plane} (hm : p.field.eval m=0) (h₀ : m.2≠0)
    {s b : ℝ} (hy : 0 < y) (hb : y≤b) (hs : s ≤ |cubic p m y|) :
    (s/b^2)*|y-m.2| ≤ |p.R y| := by
  have h := congrArg abs (cubic_eq hm h₀ hy.ne')
  rw [abs_mul,abs_sq,abs_mul] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos (hy.trans_le hb))]
  linarith only [h,mul_le_mul_of_nonneg_right ((sq_le_sq₀ hy.le (hy.le.trans hb)).mpr hb) (abs_nonneg (p.R y)),
    mul_le_mul_of_nonneg_left hs (abs_nonneg (y-m.2))]

/-- A compact wing, or any strip with no other root, admits a positive
linear modulus. The mark need not lie in the interval. -/
theorem modulus {m : Plane} (hm : p.field.eval m=0) (h₀ : m.2≠0)
    (hd : p.field.det m ≠ 0) {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (hz : ∀ y∈Icc a b, p.R y=0 → y=m.2) :
    ∃ s>0, ∀ y∈Icc a b, s*|y-m.2|≤|p.R y| := by
  have hc : Continuous (fun y => |cubic p m y|) := by unfold cubic;fun_prop
  obtain ⟨u,hu,hh⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
  have hmin := abs_pos.mpr (cubic_nonzero hm h₀ hd (ha.trans_le hu.1).ne' (hz _ hu))
  exact ⟨_,div_pos hmin (sq_pos_of_pos (ha.trans_le hab)),fun y hy =>
    scalar_modulus hm h₀ (ha.trans_le hy.1) hy.2 (hh hy)⟩


/-- The modulus persists on an enlarged interval, uniformly for nearby
coefficients and a continuously moving mark. -/
theorem uniform_modulus {X : Type*} [TopologicalSpace X] (p : X → Params) (m : X → Plane) (x : X)
    (hA : ContinuousAt (fun y => (p y).A) x)
    (hq : ContinuousAt (fun y => (p y).q) x) (hC : ContinuousAt (fun y => (p y).C) x)
    (he : ContinuousAt (fun y => (p y).e) x) (hj : ContinuousAt (fun y => (p y).j) x)
    (hu : ContinuousAt m x) (ht : 1+2*(p x).q≠0)
    (hm : (p x).field.eval (m x)=0) (h₀ : (m x).2≠0)
    (hd : (p x).field.det (m x)≠0) {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (hz : ∀ y∈Icc a b, (p x).R y=0 → y=(m x).2) :
    ∃ l r s : ℝ, 0<l ∧ l<a ∧ b<r ∧ 0<s ∧
      ∀ᶠ i in 𝓝 x, (p i).field.eval (m i)=0 → ∀ y∈Icc l r, s*|y-(m i).2| ≤ |(p i).R y| := by
  let f y := |cubic (p x) (m x) y|
  have hcont : Continuous f := by unfold f cubic; fun_prop
  have hpos (y : ℝ) (hy : y∈Icc a b) : 0<f y :=
    abs_pos.mpr (cubic_nonzero hm h₀ hd (ha.trans_le hy.1).ne' (hz _ hy))
  obtain ⟨l,u,hl,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hcont.continuousAt.tendsto.eventually_const_lt (hpos a (left_mem_Icc.mpr hab)))
  obtain ⟨v,r,hb,hvr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hcont.continuousAt.tendsto.eventually_const_lt (hpos b (right_mem_Icc.mpr hab)))
  obtain ⟨l',hll,hla⟩ := exists_between (max_lt hl.1 ha)
  obtain ⟨r',hbr,hrr⟩ := exists_between hb.2
  have hlp := (le_max_right l 0).trans_lt hll
  have hrp := ha.trans (hab.trans_lt hbr)
  have hlr := hla.le.trans (hab.trans hbr.le)
  have ext (y : ℝ) (hy : y∈Icc l' r') : 0<f y := by
    rcases le_total y a with h|h
    · exact hlu ⟨((le_max_left l 0).trans_lt hll).trans_le hy.1,h.trans_lt hl.2⟩
    rcases le_total b y with g|g
    · exact hvr ⟨hb.1.trans_le g,hy.2.trans_lt hrr⟩
    exact hpos y ⟨h,g⟩
  obtain ⟨z,hz',hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr) hcont.continuousOn
  have hv := ext z hz'
  have htp : ContinuousAt (fun y => (p y).t) x := by unfold Params.t; fun_prop (disch := assumption)
  have hnear : ∀ᶠ i in 𝓝 x, ∀ y∈Icc l' r', f z/2 < |cubic (p i) (m i) y| := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    have H (g : X → ℝ) (hg : ContinuousAt g x) : ContinuousAt (fun w : X×ℝ => g w.1) (x,y) :=
      hg.comp_of_eq continuousAt_fst rfl
    have h₁ := H _ htp
    have h₂ := H _ hA
    have h₃ := H _ hC
    have h₄ := H _ he
    have h₅ := H _ hj
    have h₆ := H _ hu.snd
    have hc : ContinuousAt (fun w : X×ℝ => |cubic (p w.1) (m w.1) w.2|) (x,y) := by
      unfold cubic; fun_prop
    exact hc.tendsto.eventually_const_lt ((half_lt_self hv).trans_le (hmin hy))
  refine ⟨l',r',f z/2/r'^2,hlp,hla,hbr,by positivity,?_⟩
  filter_upwards [hnear,hu.snd.eventually_ne h₀] with i hi hi'
  intro hmi y hy
  exact scalar_modulus hmi hi' (hlp.trans_le hy.1) hy.2 (hi y hy).le

end ChamberFlightPeriod
