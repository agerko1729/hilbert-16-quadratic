/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberAffineMotion.lean from the manuscript archive.
   Only imports have been renamed. -/
/-
Splitting of the upper loop on the simultaneous locus with zero
trace, zero first focal quantity, and a double zero opposite.
This proof uses the two variational columns along a single loop.
-/
import StrandRefAffineAct261

open Set Filter Topology
open ChamberAffineAct
open ChamberAffineSmall (H P)
noncomputable section
namespace ChamberAffineMotion
variable {r K : ℝ}

def X (r K z v : ℝ) := v-K+P r z
def Y (r z v : ℝ) := -G r z*v
def aux (r K z v : ℝ) := v*(c r*X r K z v+T r (c r) z)

structure Arc (r K : ℝ) where
  range : Range r
  z : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  side : ∀ t, -r < z t ∧ z t < 1
  vp : ∀ t, 0 < v t
  wp : ∀ t, 0 < w t
  dx : ∀ t, HasDerivAt z (X r K (z t) (v t)) t
  dy : ∀ t, HasDerivAt v (Y r (z t) (v t)) t
  dw : ∀ t, HasDerivAt w ((G r (z t)-Pz r (z t))*w t) t

namespace Arc
variable (a : Arc r K)

def F (t : ℝ) := X r K (a.z t) (a.v t)
def V (t : ℝ) := Y r (a.z t) (a.v t)
def B (t : ℝ) := aux r K (a.z t) (a.v t)

structure Vary (m n : ℝ → ℝ) (t : ℝ) : Prop where
  dm : HasDerivAt m (n t+Pz r (a.z t)*m t+Pr r (a.z t)-Kr r K) t
  dn : HasDerivAt n (-(Gz r (a.z t)*m t+Gr r (a.z t))*a.v t-G r (a.z t)*n t) t

def residual (m n : ℝ → ℝ) (t : ℝ) :=
  a.w t*(m t*a.V t-n t*a.F t-a.B t)

def pressure (t : ℝ) := a.w t*a.v t*GE r (c r) (a.z t)

variable {m n : ℝ → ℝ} {t : ℝ}

theorem derivative (b : a.Vary m n t) :
    HasDerivAt (a.residual m n) (a.pressure t) t := by
  have hz := (a.side t).1
  have dz := a.dx t
  have dv := a.dy t
  have dg := (dz_G hz).comp t dz
  have dp := (dz_P a.range hz).comp t dz
  have df := (dv.sub_const K).add dp
  have dr := (dz_Hr a.range.pos hz).comp t dz
  have dh := (dz_H a.range.pos hz).comp t dz
  have dt := (dr.add (dh.const_mul (c r))).add_const (s₀ r)
  have db := dv.mul ((df.const_mul (c r)).add dt)
  have du := (b.dm.mul (dg.neg.mul dv)).sub (b.dn.mul df)
  apply ((a.dw t).mul (du.sub db)).congr_deriv
  dsimp [Function.comp_def, pressure, Kr, GE, T, X,Y]
  ring

private theorem exp_decay {s L : ℝ → ℝ} {g : ℝ} (hg : g < 0)
    (sp : ∀ t, 0 < s t) (ds : ∀ t, HasDerivAt s (L t*s t) t)
    (hL : Tendsto L atTop (𝓝 g)) : Tendsto s atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (show g<g/2 by linarith)))
  let f (t : ℝ) := Real.log (s t) - g/2*t
  have df (t) : HasDerivAt f (L t-g/2) t := by
    apply (((ds t).log (sp t).ne').sub ((hasDerivAt_id' t).const_mul (g/2))).congr_deriv
    rw [mul_div_cancel_right₀ _ (sp t).ne',mul_one]
  have dec : StrictAntiOn f (Ici d) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun t _ => (df t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(df t).deriv]
    exact sub_neg.mpr (hd t (interior_subset ht))
  have hlog : Tendsto (fun t => Real.log (s t)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_gt_atTop d, eventually_ge_atTop ((b-f d)/(g/2))] with t ht hv
    have hw := dec (le_refl d) ht.le ht
    change Real.log (s t)-g/2*t < f d at hw
    have := (div_le_iff_of_neg (show g/2<0 by linarith)).mp hv
    linarith
  simpa only [Function.comp_def,Real.exp_log (sp _)] using Real.tendsto_exp_atBot.comp hlog

private theorem back_decay {s L : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
    (sp : ∀ t, 0 < s t) (ds : ∀ t, HasDerivAt s (L t*s t) t)
    (hL : Tendsto L atBot (𝓝 g)) : Tendsto s atBot (𝓝 0) := by
  have dh (t) : HasDerivAt (fun u => s (-u)) (-L (-t)*s (-t)) t := by
    apply ((ds (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv
    ring
  have hh := exp_decay (neg_neg_of_pos hg) (fun t => sp (-t)) dh
    (hL.comp tendsto_neg_atTop_atBot).neg
  simpa [Function.comp_def] using hh.comp tendsto_neg_atBot_atTop

def scale (t : ℝ) := a.w t*(1-a.z t)
def rate (t : ℝ) := G r (a.z t)-Pz r (a.z t)+a.F t/(a.z t-1)

theorem scale_pos (t : ℝ) : 0 < a.scale t := mul_pos (a.wp t) (sub_pos.mpr (a.side t).2)

theorem dscale (t : ℝ) : HasDerivAt a.scale (a.rate t*a.scale t) t := by
  have hn : a.z t - 1 ≠ 0 := (sub_neg_of_lt (a.side t).2).ne
  apply ((a.dw t).mul ((a.dx t).const_sub 1)).congr_deriv
  unfold rate scale F
  field_simp
  ring

structure Ray (l : Filter ℝ) (g : ℝ) : Prop where
  zr : Tendsto a.z l (𝓝 1)
  slope : Tendsto (fun t => (a.v t-(K-P r 1))/(a.z t-1)) l (𝓝 g)

variable {l : Filter ℝ} {g : ℝ}

private theorem limit_slope (e : a.Ray l g) {V : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt V d 1) :
    Tendsto (fun t => (V (a.z t)-V 1)/(a.z t-1)) l (𝓝 d) := by
  have hf : Tendsto a.z l (𝓝[≠] 1) := tendsto_nhdsWithin_iff.2
    ⟨e.zr, Filter.Eventually.of_forall (fun t => (a.side t).2.ne)⟩
  simpa only [Function.comp_def, slope_def_field] using hd.tendsto_slope.comp hf

theorem v_limit (e : a.Ray l g) : Tendsto a.v l (𝓝 (K-P r 1)) := by
  have hl := (e.slope.mul (e.zr.sub_const 1)).add_const (K-P r 1)
  simp only [sub_self,mul_zero,zero_add] at hl
  apply hl.congr'
  filter_upwards with t
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (a.side t).2.ne),sub_add_cancel]

theorem speed (e : a.Ray l g) :
    Tendsto (fun t => a.F t/(a.z t-1)) l (𝓝 (g + Pz r 1)) := by
  have hz : -r < 1 := by linarith [a.range.pos]
  apply (e.slope.add (a.limit_slope e (dz_P a.range hz))).congr'
  filter_upwards with t
  unfold F X
  ring

theorem rate_limit (e : a.Ray l g) : Tendsto a.rate l (𝓝 g) := by
  have hr := a.range.pos
  have hz : -r < 1 := by linarith
  have hc : ContinuousAt (Pz r) 1 := by
    unfold Pz ChamberHermite.S
    fun_prop (disch := positivity)
  have hg : G r 1 = 0 := by simp [G]
  have hd := (((dz_G hz).continuousAt.tendsto.comp e.zr).sub (hc.tendsto.comp e.zr)).add (a.speed e)
  rw [hg,show 0 - Pz r 1 + (g+Pz r 1)=g by ring] at hd
  exact hd

theorem endpoint (e : a.Ray l g) (hp : Tendsto a.scale l (𝓝 0))
    {x y : ℝ} (hm : Tendsto m l (𝓝 x)) (hn : Tendsto n l (𝓝 y)) :
    Tendsto (a.residual m n) l (𝓝 0) := by
  have hr := a.range.pos
  have hz : -r < 1 := by linarith
  have hf := a.speed e
  have hv := a.v_limit e
  have hg := a.limit_slope e (dz_G hz)
  rw [show G r 1 = 0 by simp [G]] at hg
  simp only [sub_zero] at hg
  have th : HasDerivAt (T r (c r)) (Gr r 1 + c r*G r 1) 1 :=
    ((dz_Hr hr hz).add ((dz_H hr hz).const_mul (c r))).add_const (s₀ r)
  have ht := a.limit_slope e th
  rw [terminal (ChamberAffineSmall.height_pos hr)] at ht
  simp only [sub_zero] at ht
  have hl := hp.mul (((hm.mul hg).mul hv).add (hn.mul hf) |>.add
    (hv.mul ((hf.const_mul (c r)).add ht)))
  rw [zero_mul] at hl
  apply hl.congr'
  filter_upwards with t
  have hh : a.z t - 1 ≠ 0 := sub_ne_zero.mpr (a.side t).2.ne
  dsimp [residual,scale,V,B,Y,aux,F]
  field_simp
  ring

private theorem anti {s : Set ℝ} (cv : Convex ℝ s)
    (hb : ∀ t ∈ s, a.Vary m n t) : AntitoneOn (a.residual m n) s := by
  refine antitoneOn_of_deriv_nonpos cv
    (fun x hx => (a.derivative (hb x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (a.derivative (hb x (interior_subset hx))).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(a.derivative (hb x (interior_subset hx))).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (a.wp x) (a.vp x)).le
    (nonpos a.range (a.side x).1 (a.side x).2)

theorem outgoing (e : a.Ray atBot g) (hg : 0 < g)
    (hb : ∀ t ≤ 0, a.Vary m n t)
    {x y : ℝ} (hm : Tendsto m atBot (𝓝 x)) (hn : Tendsto n atBot (𝓝 y)) :
    a.residual m n 0 < 0 := by
  have hd := back_decay hg a.scale_pos a.dscale (a.rate_limit e)
  have hl := a.endpoint e hd hm hn
  obtain ⟨s,hs⟩ := eventually_atBot.1 (e.zr.eventually (lt_mem_nhds zero_lt_one))
  let b := min s 0
  have h₀ : b ≤ 0 := min_le_right _ _
  have hpos (t) (ht : t ≤ b) : 0 < a.z t := hs _ (ht.trans (min_le_left _ _))
  have hmono := a.anti (convex_Iic 0) hb
  have hdec : StrictAntiOn (a.residual m n) (Iic b) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic _) (fun t ht =>
      (a.derivative (hb t (ht.trans h₀))).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' : t ∈ Iic b := interior_subset ht
    rw [(a.derivative (hb t ((show t ≤ b from ht').trans h₀))).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (a.wp t) (a.vp t))
      (negative a.range (a.side t).1 (a.side t).2 (hpos _ ht').ne').2
  have h₁ : b-1 < b := by linarith
  have h₂ : a.residual m n (b-1) ≤ 0 := ge_of_tendsto hl
    ((eventually_lt_atBot (b-1)).mono (fun t ht => (hdec (ht.trans h₁).le h₁.le ht).le))
  exact lt_of_le_of_lt (hmono h₀ (le_refl (0:ℝ)) h₀) ((hdec h₁.le (le_refl b) h₁).trans_le h₂)

theorem incoming (e : a.Ray atTop g) (hg : g < 0)
    (hb : ∀ t, 0 ≤ t → a.Vary m n t)
    {x y : ℝ} (hm : Tendsto m atTop (𝓝 x)) (hn : Tendsto n atTop (𝓝 y)) :
    0 ≤ a.residual m n 0 := by
  have hd := exp_decay hg a.scale_pos a.dscale (a.rate_limit e)
  have hl := a.endpoint e hd hm hn
  have hmono := a.anti (convex_Ici 0) hb
  exact le_of_tendsto hl ((eventually_ge_atTop 0).mono (fun t ht => hmono (le_refl (0:ℝ)) ht ht))

structure Families (m n x y : ℝ → ℝ) : Prop where
  left : ∀ t ≤ 0, a.Vary m n t
  right : ∀ t, 0 ≤ t → a.Vary x y t
  ul : ∃ g > 0, a.Ray atBot g
  sl : ∃ g < 0, a.Ray atTop g
  dm : ∃ b, Tendsto m atBot (𝓝 b)
  dn : ∃ b, Tendsto n atBot (𝓝 b)
  dx : ∃ b, Tendsto x atTop (𝓝 b)
  dy : ∃ b, Tendsto y atTop (𝓝 b)

/-- Normal response at any point of the loop, in the clockwise chart. -/
theorem physical {x y : ℝ → ℝ} (p : a.Families m n x y) :
    (m 0-x 0)*a.V 0 - (n 0-y 0)*a.F 0 < 0 := by
  obtain ⟨u,hu,eu⟩ := p.ul
  obtain ⟨v,hv,ev⟩ := p.sl
  have ho := a.outgoing eu hu p.left p.dm.choose_spec p.dn.choose_spec
  have hi := a.incoming ev hv p.right p.dx.choose_spec p.dy.choose_spec
  unfold residual at ho hi
  have hh := (mul_lt_mul_iff_of_pos_left (a.wp 0)).mp (ho.trans_le hi)
  linarith

theorem ascending {x y : ℝ → ℝ} (p : a.Families m n x y)
    (hz : a.z 0=0) (hp : K < a.v 0) : y 0 < n 0 := by
  have h := a.physical p
  have hv : a.V 0 = 0 := by simp [V,Y,hz,G]
  have hf : 0 < a.F 0 := by simpa [F,X,hz,P] using hp
  rw [hv,mul_zero,zero_sub,neg_lt_zero] at h
  exact sub_pos.mp (pos_of_mul_pos_left h hf.le)

end Arc
end ChamberAffineMotion
