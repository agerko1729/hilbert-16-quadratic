/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles

/-!
For the larger saddle chart with corrected roots above A, transfer
one occupied strong sink to a node with two positive damping roots.
Some proofs adapt DefiniteMiddle.lean, DefiniteSource.lean and
Mechanical.lean in agerko1729/hilbert-16-quadratic at
6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
-/
namespace ChamberInputs
noncomputable section
open Set FourCycles FourCycles.Oblique

section
open FourCycles.Perko.Chart

/-- A repeated damping root makes the energy monotone. On a periodic
orbit this would force the squared distance to that root to be constant. -/
theorem strict_damping {c : Perko.Chart} {a : Plane}
    (h : a ∈ c.field.marks) (hy : 0 < a.2) (hb : c.B < 0) :
    0 < c.d^2+4*c.B*(1+2*c.q)*c.g := by
  obtain ⟨r,_,he⟩ := mark_root h
  have heq : c.d^2+4*c.B*(1+2*c.q)*c.g = (2*c.B*r+c.d)^2 := by
    linear_combination -4*c.B*he
  refine lt_of_le_of_ne (heq.symm ▸ sq_nonneg _) ?_
  intro hzero
  obtain ⟨Γ, ⟨⟨z, hz, hm, ⟨T, hT, hp⟩, rfl⟩, _⟩, _, hs⟩ := h
  let L : Loop c.field := ⟨z, hz, hm, T, hT, hp⟩
  have hpos : ∀ s, 0 < y L s := by
    rcases half_plane L with h₁|h₂
    · exact h₁
    have hq := frame.surrounds_level (L:=L) hs
    simp only [height] at hq
    obtain ⟨s,hs⟩ := hq.2
    exact ((hy.trans hs).not_gt (h₂ s)).elim
  have hid (s : ℝ) : 4*c.B*y L s*c.damping (y L s) = (2*c.B*y L s+c.d)^2 := by
    unfold damping
    have hn := (hpos s).ne'
    field_simp
    nlinarith only [hzero]
  obtain ⟨E,hpe,hE⟩ := periodic_energy L
  have hd (s : ℝ) : c.damping (y L s) ≤ 0 := by
    by_contra! hp
    have hn : 4*c.B*y L s*c.damping (y L s) < 0 := by
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by norm_num) hb) (hpos s)) hp
    rw [hid s] at hn
    exact (sq_nonneg _).not_gt hn
  have hanti : Antitone E := antitone_of_deriv_nonpos
    (fun s => (hE s).differentiableAt)
    (fun s => (hE s).deriv.symm ▸ mul_nonpos_of_nonpos_of_nonneg (hd s) (sq_nonneg _))
  have ec (s t : ℝ) : E s = E t := by
    obtain ⟨v,hv,he⟩ := hpe.exists_mem_Ioc L.pos s t
    rw [he]
    exact le_antisymm (hanti hv.1.le) ((hpe t).symm.trans_le (hanti hv.2))
  let f : ℝ → ℝ := fun s => (2*c.B*y L s+c.d)^2
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have he0 : deriv E s = 0 := (show IsLocalMin E s from
      Filter.Eventually.of_forall fun t => (ec s t).le).deriv_eq_zero
    rw [(hE s).deriv,mul_eq_zero,sq_eq_zero_iff] at he0
    refine ((((y_velocity L s).const_mul (2*c.B)).add_const c.d).pow 2).congr_deriv ?_
    rcases he0 with he|he
    · have he' := hid s
      rw [he,mul_zero] at he'
      have hx := sq_eq_zero_iff.mp he'.symm
      simp [hx]
    · have hv := (mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)
      simp [hv]
  obtain ⟨t,ht⟩ := damping_zero L
  have hc (s : ℝ) : 2*c.B*y L s+c.d = 0 := by
    have hv := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
      (fun t => (hf t).deriv) s t
    have he' := hid t
    rw [ht,mul_zero] at he'
    exact sq_eq_zero_iff.mp (hv.trans he'.symm)
  apply frame.nonconstant L (y L 0)
  intro s
  rw [height]
  apply mul_left_cancel₀ hb.ne
  linarith only [hc s,hc 0]

/-- A Lyapunov test. Write u for the mechanical velocity, D for the
damping and f for the mechanical force. If b ≠ 0 and D < b f on
the entire ordinate projection, then the mechanical motion cannot close.
The exponential eliminates a potential singularity at 1 + b u = 0. -/
theorem damping_below_force {c : Perko.Chart} (L : Loop c.field) {b : ℝ}
    (hb : b ≠ 0) (h : ∀ t, c.damping (y L t) < b*(Real.exp (-c.q*u L t)*c.R (y L t))) :
    False := by
  obtain ⟨E,hpe,hE⟩ := periodic_energy L
  let w := scaled L
  let f := fun t => Real.exp (-c.q*u L t)*c.R (y L t)
  let a := fun t => c.damping (y L t)
  let H := fun t => w t^2/2-E t
  let V := fun t => (1+b*w t)*Real.exp (b^2*H t-b*w t)
  have hw (t) : HasDerivAt w (a t*w t+f t) t := scaled_velocity L t
  have hH (t) : HasDerivAt H (w t*f t) t := by
    have he : HasDerivAt E (a t*w t^2) t := hE t
    refine ((((hw t).pow 2).div_const 2).sub he).congr_deriv ?_
    ring
  have hV (t) : HasDerivAt V
      (b^2*Real.exp (b^2*H t-b*w t)*(b*f t-a t)*w t^2) t := by
    refine ((((hw t).const_mul b).const_add 1).mul
      (((hH t).const_mul (b^2)).sub ((hw t).const_mul b)).exp).congr_deriv ?_
    dsimp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    ring
  have hp : Function.Periodic V L.T := by
    intro t
    unfold V H w scaled u v y
    rw [L.per,hpe]
  have hu (t) : 0 < b^2*Real.exp (b^2*H t-b*w t)*(b*f t-a t) :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hb) (Real.exp_pos _)) (sub_pos.mpr (h t))
  have hm : Monotone V := monotone_of_deriv_nonneg
    (fun s => (hV s).differentiableAt)
    (fun s => (hV s).deriv.symm ▸ mul_nonneg (hu s).le (sq_nonneg _))
  have hd (s : ℝ) : deriv (y L) s = 0 := by
    have hs (t : ℝ) : V s ≤ V t := by
      obtain ⟨v,hv,he⟩ := hp.exists_mem_Ioc L.pos t s
      exact (hm hv.1.le).trans_eq he.symm
    have hz : deriv V s = 0 := (show IsLocalMin V s from
      Filter.Eventually.of_forall hs).deriv_eq_zero
    rw [(hV s).deriv,mul_eq_zero,sq_eq_zero_iff] at hz
    have hw' := hz.resolve_left (hu s).ne'
    have hv := (mul_eq_zero.mp hw').resolve_left (Real.exp_ne_zero _)
    rw [(y_velocity L s).deriv,hv,mul_zero]
  apply frame.nonconstant L (y L 0)
  intro s
  rw [height]
  exact is_const_of_deriv_eq_zero (fun t => (y_velocity L t).differentiableAt) hd s 0

private theorem nodal_force {c : Perko.Chart} (hg : c.g = 0) (hq : 1 < c.q)
    (hc : c.C < 0) (hj : 0 < c.j) (hb : c.B < 0)
    {s : ℝ} (hs : 0 < s) (hr : c.R s = 0) (ht : c.damping s < 0) :
    ∃ b, 0 < b ∧ ∀ z > 0, c.damping z < b*(Real.exp (-c.q*Real.log z)*c.R z) := by
  have hd (z : ℝ) : c.damping z = c.d+c.B*z := by simp [damping,hg]
  have he (z : ℝ) : c.R z = c.C*z^2+c.e*z+c.j := by
    simp [Perko.Chart.R,Perko.Chart.field,Poly.eval,hg]
  rw [he] at hr
  rw [hd] at ht
  let J := c.j/s
  have hJ : 0 < J := div_pos hj hs
  let f := fun z => -c.C*Real.exp ((1-c.q)*Real.log z)+J*Real.exp (-c.q*Real.log z)
  have hf (z : ℝ) : 0 < f z :=
    add_pos (mul_pos (neg_pos.mpr hc) (Real.exp_pos _)) (mul_pos hJ (Real.exp_pos _))
  have hR (z : ℝ) (h : 0 < z) : Real.exp (-c.q*Real.log z)*c.R z = (s-z)*f z := by
    have hx : c.R z = (s-z)*(-c.C*z+J) := by
      rw [he]
      have := hs.ne'
      unfold J
      field_simp
      linear_combination z*hr
    rw [hx]
    unfold f
    rw [show (1-c.q)*Real.log z = -c.q*Real.log z+Real.log z by ring,
      Real.exp_add,Real.exp_log h]
    ring
  have hm : AntitoneOn f (Ioi 0) := by
    intro x hx y hy hxy
    have ht := Real.log_le_log hx hxy
    have h₁ : 1-c.q ≤ 0 := (sub_neg.mpr hq).le
    have h₂ : -c.q ≤ 0 := (neg_neg_of_pos (zero_lt_one.trans hq)).le
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht h₁)) (neg_pos.mpr hc).le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht h₂)) hJ.le)
  let b := -c.B/f s
  have hp : 0 < b := div_pos (neg_pos.mpr hb) (hf s)
  refine ⟨b,hp,?_⟩
  have heq : b*f s = -c.B := div_mul_cancel₀ _ (hf s).ne'
  intro z hz
  rw [hd,hR z hz]
  have hn : (s-z)*f s ≤ (s-z)*f z := by
    rcases le_total z s with h|h
    · exact mul_le_mul_of_nonneg_left (hm hz hs h) (sub_nonneg.mpr h)
    · exact mul_le_mul_of_nonpos_left (hm hs hz h) (sub_nonpos.mpr h)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hn hp.le)
  rw [mul_left_comm b,heq]
  linarith only [ht]

end

variable {p : Params} {m : Plane}

private def B₀ (p : Params) := 1-p.A-(p.α+p.β)/p.θ
private def C₀ (p : Params) := -p.A-(p.α-p.A*p.β)/p.θ
private def poly (p : Params) (x : ℝ) := x^2+B₀ p*x+C₀ p

private theorem form (ht : p.θ ≠ 0) (x : ℝ) :
    Positive.correction p x = -p.θ*poly p x := by
  unfold Positive.correction poly B₀ C₀
  field_simp
  ring

private theorem real_pair (q : Params) (l n u v : ℝ) (hl : l < n)
    (hu : 0 < u) (hv : 0 < v) (hw : u*poly q l+v*poly q n=0) :
    ∃ σ ρ : ℝ, σ < ρ ∧ ∀ x, poly q x = (x-σ)*(x-ρ) := by
  let D := B₀ q^2-4*C₀ q
  have he (x : ℝ) : 4*poly q x=(2*x+B₀ q)^2-D := by unfold poly D; ring
  have hd : 0 < D := by
    by_contra! ha
    have hp (x : ℝ) : 0 ≤ poly q x :=
      by linarith only [ha,he x,sq_nonneg (2*x+B₀ q)]
    have hz₁ : u*poly q l = 0 := by
      linarith only [mul_nonneg hu.le (hp l),mul_nonneg hv.le (hp n),hw]
    have hz₂ : v*poly q n = 0 := by linarith only [hz₁,hw]
    have hh (x : ℝ) (hx : poly q x = 0) : 2*x+B₀ q=0 := by
      apply sq_eq_zero_iff.mp
      linarith only [he x,ha,hx,sq_nonneg (2*x+B₀ q)]
    linarith only [hh l ((mul_eq_zero.mp hz₁).resolve_left hu.ne'),
      hh n ((mul_eq_zero.mp hz₂).resolve_left hv.ne'),hl]
  refine ⟨(-B₀ q-Real.sqrt D)/2,(-B₀ q+Real.sqrt D)/2,?_,?_⟩
  · linarith only [Real.sqrt_pos.mpr hd]
  intro x
  linarith only [he x,Real.sq_sqrt hd.le]

/-- At a single match the corrected polynomial has two simple roots.
Unless the lower lies below the negative pole, the upper lies strictly
above the positive pole. -/
theorem corrected_pair (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (ht : p.θ ≠ 0) (h : Saddle.matched p) :
    ∃ σ ρ : ℝ, σ < ρ ∧ 0 < ρ ∧ (σ < -1 ∨ p.A < ρ) ∧
      ∀ x, Positive.correction p x = -p.θ*(x-σ)*(x-ρ) := by
  obtain ⟨l,n,hl,h₁,h₂,hf,hw⟩ := h.1
  have hn := hA.trans h₂
  have hln := h₁.trans h₂
  have hsl := Saddle.S_pos p hl
  have hsn := Saddle.S_pos p hn
  have hs : Saddle.S p l < Saddle.S p n := Real.rpow_lt_rpow hl.le hln hk
  rw [Saddle.height_eq p (by linarith)] at hf
  have he : Saddle.F p l = Saddle.F p n := by linarith only [hf]
  rw [Positive.correction_force p hq (sub_pos.mp hk) hA hl h₁.ne,
    Positive.correction_force p hq (sub_pos.mp hk) hA hn h₂.ne',he,form ht,form ht] at hw
  let u := (n-p.A)*(1+n)*Saddle.S p l
  let v := (p.A-l)*(1+l)*Saddle.S p n
  have hu : 0 < u := mul_pos (mul_pos (sub_pos.mpr h₂) (by linarith)) hsl
  have hv : 0 < v := mul_pos (mul_pos (sub_pos.mpr h₁) (by linarith)) hsn
  have hid : u*poly p l+v*poly p n=0 := by
    have hL : (l-p.A)*(1+l) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h₁.ne) (by linarith)
    have hR : (n-p.A)*(1+n) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h₂.ne') (by linarith)
    rw [add_right_inj,div_eq_div_iff hL hR] at hw
    apply mul_left_cancel₀ ht
    unfold u v
    linear_combination -hw
  obtain ⟨σ,ρ,hr,hpair⟩ := real_pair p l n u v hln hu hv hid
  rw [hpair l,hpair n] at hid
  have hρ : 0 < ρ := by
    by_contra! ha
    have h₁ := sub_pos.mpr (ha.trans_lt hl)
    have h₂ := sub_pos.mpr (ha.trans_lt hn)
    have h₃ := sub_pos.mpr (hr.trans (ha.trans_lt hl))
    have h₄ := sub_pos.mpr (hr.trans (ha.trans_lt hn))
    exact (add_pos (mul_pos hu (mul_pos h₃ h₁)) (mul_pos hv (mul_pos h₄ h₂))).ne' hid
  refine ⟨σ,ρ,hr,hρ,?_,fun x => by rw [form ht,hpair,mul_assoc]⟩
  by_contra! ha
  obtain ⟨hσ,ha⟩ := ha
  have hnr := ha.trans_lt h₂
  have hns := hr.trans hnr
  have hls : σ < l := by
    by_contra! ha
    have he := mul_nonneg hu.le (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha)
      (sub_nonpos.mpr (ha.trans hr.le)))
    have hx := mul_pos hv (mul_pos (sub_pos.mpr hns) (sub_pos.mpr hnr))
    linarith only [he,hx,hid]
  have ht : (1+n)*(l-σ) ≤ (1+l)*(n-σ) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hln.le) (show 0 ≤ 1+σ by linarith)]
  have hg : (1+n)*(l-σ)*Saddle.S p l < (1+l)*(n-σ)*Saddle.S p n :=
    (mul_lt_mul_of_pos_left hs (mul_pos (by linarith) (sub_pos.mpr hls))).trans_le
      (mul_le_mul_of_nonneg_right ht hsn.le)
  have hi : 0 < u*((l-σ)*(l-p.A))+v*((n-σ)*(n-p.A)) := by
    have hd := mul_pos (mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)) (sub_pos.mpr hg)
    unfold u v
    linarith only [hd]
  have he := mul_nonneg (sub_nonneg.mpr ha)
    (add_pos (mul_pos hu (sub_pos.mpr hls)) (mul_pos hv (sub_pos.mpr hns))).le
  linarith only [hid,hi,he]

theorem corrected_above (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (ha : p.θ*p.α < 0) (hb : 0 < p.θ*p.β) (hm : Saddle.matched p) :
    ∃ σ ρ : ℝ, p.A < σ ∧ σ < ρ ∧
      ∀ x, Positive.correction p x = -p.θ*(x-σ)*(x-ρ) := by
  have ht := left_ne_zero_of_mul ha.ne
  obtain ⟨σ,ρ,hr,hρ,ho,hh⟩ := corrected_pair hA hq hk ht hm
  have hx : p.A < ρ := by
    rcases ho with ho|ho
    · have he := congrArg (fun x => p.θ*x) (hh (-1))
      unfold Positive.correction at he
      have hu := mul_neg_of_pos_of_neg hb (show -1-p.A<0 by linarith)
      have hv := mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero ht) (sub_pos.mpr ho))
        (show -1-ρ < 0 by linarith)
      linarith only [he,hu,hv]
    exact ho
  have hσ : p.A < σ := by
    have he := congrArg (fun x => p.θ*x) (hh p.A)
    unfold Positive.correction at he
    by_contra! hn
    have hv := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sq_nonneg p.θ) (sub_nonneg.mpr hn)) (sub_neg.mpr hx).le
    linarith only [he,hv,mul_neg_of_neg_of_pos ha (show 0 < 1+p.A by linarith)]
  exact ⟨σ,ρ,hσ,hr,hh⟩

theorem larger_sink_roots (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (ht : p.θ < 0) (hb : p.β < 0)
    (hm : m ∈ p.field.marks) (hy : 0 < m.2) (hs : p.field.trace m < 0) :
    p.α+p.β < 0 ∧ ∃ σ ρ : ℝ, p.A < σ ∧ σ < ρ ∧
      ∀ x, Positive.correction p x = -p.θ*(x-σ)*(x-ρ) := by
  have hp := p.saddleRange_of_positive hA hq (sub_pos.mp hk)
  have ha : 0 < p.α := by
    rcases Params.sign_of_upper_mark hp hy hm with ⟨_,ha⟩|⟨he,_⟩|⟨he,_⟩
    · exact ha
    · exact (hs.ne he).elim
    exact (hs.not_gt he).elim
  obtain ⟨σ,ρ,hσ,hr,hh⟩ := corrected_above hA hq hk (mul_neg_of_neg_of_pos ht ha)
    (mul_pos_of_neg_of_neg ht hb) ((Saddle.regular_nest hp hy).matched hm)
  refine ⟨?_,σ,ρ,hσ,hr,hh⟩
  have h₀ := hh 0
  have h₁ := hh 1
  unfold Positive.correction at h₀ h₁
  linarith only [h₀,h₁,mul_neg_of_neg_of_pos ht (show 0 < σ+ρ+1-p.A by linarith)]

/-- The node direction without assuming any shape of the corrected
polynomial. -/
theorem larger_node (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (hd : 0 < disc p) (ht : p.θ < 0) :
    ∃ d : Definite.Direction p, d.r = plus p ∧ 1 < d.v.q ∧ d.v.B < 0 := by
  have hu := sub_pos.mp hk
  have hn : 1+2*p.q ≠ 0 := by linarith
  have hC : p.C < 0 := by
    rw [Saddle.theta_eq] at ht
    have hγ : 0 < p.γ := by unfold Params.γ Params.t; positivity
    linarith only [ht,div_pos hγ hk]
  let r := plus p
  have hv := Real.sqrt_pos.mpr hd
  have hs := Real.sq_sqrt hd.le
  change Real.sqrt (disc p)^2 = 1+4*p.k*p.C at hs
  have hs' : Real.sqrt (disc p) < 1 := by nlinarith only [hs,mul_neg_of_pos_of_neg hk hC]
  have h₁ : 0 < r := by unfold r plus; positivity
  have h₂ : 2*p.k*r = 1+Real.sqrt (disc p) := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hk.ne')
  have hc : 0 < c p r := by unfold c; unfold Params.k at h₂; linarith only [h₂,hs',mul_pos hq h₁]
  have hR : p.k*r^2-r = p.C := by unfold r plus; field_simp; linarith only [hs]
  have hQ : 1 < Q p r := by
    apply (one_lt_div hc).mpr
    unfold c
    unfold Params.k at h₂
    linarith only [h₂,hv]
  have hσ : σ p r = 1 := ite_eq_right hc.not_gt
  have he : p.k*p.θ = (Q p r-p.q)*p.t^2*mixed p r*c p r^2 := by
    rw [mixed,hσ,one_mul]
    unfold Params.θ Q Params.t
    rw [← hR]
    field_simp [hn,mul_comm p.q 2]
    unfold c Params.k
    ring
  have hm : mixed p r < 0 := by
    by_contra! h
    have hv := mul_neg_of_pos_of_neg hk ht
    rw [he] at hv
    have hg := sub_pos.mpr (hu.trans hQ)
    exact hv.not_ge (by positivity)
  exact ⟨⟨r,hA,hq,hk,hR,hc,zero_lt_one.trans hQ,hm.ne⟩,rfl,hQ,hm⟩

open Saddle in
theorem node_no_match (hp : p.saddleRange) (hq : 1 < p.q) (ht : p.θ < 0)
    (ha : p.α < 0) (hb : 0 ≤ p.β) : ¬matched p := by
  intro h
  obtain ⟨l,n,hl,hi,ho,he,hw⟩ := h.1
  have hn := hp.1.trans ho
  rw [height_eq p (by linarith)] at he
  have hF : F p l = F p n := by linarith only [he]
  have h₁ := force_regular p hp.1 hp.2.1 hp.2.2.1 (by linarith) hp.2.2.2 hl hi.ne
  have h₂ := force_regular p hp.1 hp.2.1 hp.2.2.1 (by linarith) hp.2.2.2 hn ho.ne'
  rw [h₁,h₂,hF] at hw
  have hk : p.k < 0 := sub_neg.mpr hq
  have hs : S p n < S p l := Real.rpow_lt_rpow_of_neg hl (hi.trans ho) hk
  have hj : J p n < J p l :=
    (div_lt_div_of_pos_right hs (show 0 < 1+n by linarith)).trans
      (div_lt_div_of_pos_left (S_pos p hl) (show 0 < 1+l by linarith) (by linarith))
  have hc : pole p l < 0 := div_neg_of_pos_of_neg (S_pos p hl) (sub_neg.mpr hi)
  have hd : 0 < pole p n := div_pos (S_pos p hn) (sub_pos.mpr ho)
  linarith only [hw,mul_pos_of_neg_of_neg ht (sub_neg.mpr hs),
    mul_nonpos_of_nonneg_of_nonpos hb (sub_neg.mpr hj).le,mul_neg_of_neg_of_pos ha (sub_pos.mpr (hc.trans hd))]

private theorem lower_image (d : Definite.Direction p) {s t : ℝ} (hs : s < t)
    (hN : d.N < 0) (hb : p.β < 0) (hsum : p.α+p.β < 0)
    (hf : ∀ x, d.divpoly x = d.N*(x-d.X s)*(x-d.X t)) : -1 < d.X s := by
  have h₁ := hf 1
  have h₀ := hf 0
  have h₂ := hf (-1)
  unfold Definite.Direction.divpoly at h₀ h₁ h₂
  have hu : d.N*(d.X s+d.X t-(p.A-1)) < 0 := by linarith only [h₀,h₁,hsum]
  have hw : 0 < d.X s+d.X t-(p.A-1) := by
    by_contra! hn
    exact hu.not_ge (mul_nonneg_of_nonpos_of_nonpos hN.le hn)
  have hd : -1 < d.X t := by linarith only [hw,d.X_mono hs,d.A]
  by_contra! he
  have hx := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hN.le
    (sub_nonneg.mpr he)) (sub_neg.mpr hd).le
  linarith only [h₂,hx,mul_neg_of_neg_of_pos hb (show 0 < 1+p.A by linarith [d.A])]

private theorem line_intercept (d : Definite.Direction p) (hg : d.v.g = 0)
    (hi : d.X 0 ∈ Ioo (-1) p.A) : 0 < d.v.j := by
  let z := zeroTraceLine p (d.X 0)
  let t := chart p d.r z
  have he : t.2 = 0 := d.YX 0
  have htr := (raw_trace p d.r d.det.ne' z).trans (zeroTrace p d.den.ne' (d.X 0))
  change d.v.field.trace t = 0 at htr
  have hz : dampingNumerator p d.r z = 0 := by
    rw [← d.projected,d.YX,Definite.Direction.poly,hg]
    ring
  have hn : Q p d.r ≠ -(1/2) := by linarith only [d.index]
  have hx := (raw_velocity p d.r d.root d.det.ne' z).trans
    (velocity_at_zero p d.r d.den.ne' hn _ hz)
  have hvel : 0 < (d.v.field.eval t).1 := by
    rw [hx]
    exact mul_pos (mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (neg_neg_of_pos d.det) d.tpos) (sub_neg.mpr hi.2)) (by linarith [hi.1])
  dsimp only [Field.trace,Field.eval,Perko.Chart.field,Poly.eval,Poly.dx,Poly.dy] at hvel htr
  rw [he] at hvel htr
  have hu : 0 < d.v.q := d.index
  nlinarith only [hvel,congrArg (fun x => x*t.1) htr,
    mul_nonneg (show 0 ≤ d.v.q+1 by linarith) (sq_nonneg t.1)]

open Perko.Chart in
theorem larger_sink_nonline (d : Definite.Direction p) (hq : 1 < d.v.q)
    (ht : d.v.B < 0) (hb : p.β < 0) (hsum : p.α+p.β < 0)
    (hm : m ∈ p.field.marks) (hy : 0 < m.2) (hs : p.field.trace m < 0) : d.v.g ≠ 0 := by
  intro hg
  let a := d.change.map m
  have hya : 0 < a.2 := d.upper ((disk_marks p.field).subset_good hm) hy
  obtain ⟨Γ,hΓ⟩ := hm
  have hmark : a ∈ d.v.field.marks := ⟨_,d.change.nest hΓ⟩
  obtain ⟨_, ⟨⟨z, hz, hm, ⟨T, hT, hp⟩, rfl⟩, _⟩, he, hsur⟩ := hmark
  let L : Loop d.v.field := ⟨z, hz, hm, T, hT, hp⟩
  have hpos : ∀ s, 0 < y L s := by
    rcases half_plane L with h₁|h₂
    · exact h₁
    have hq := frame.surrounds_level (L:=L) hsur
    simp only [height] at hq
    obtain ⟨s,hs⟩ := hq.2
    exact ((hya.trans hs).not_gt (h₂ s)).elim
  have hx : a.1 = 0 := by
    have hu := congrArg Prod.snd he
    dsimp [Field.eval,Perko.Chart.field,Poly.eval] at hu
    rw [hg] at hu
    exact (mul_eq_zero.mp (show a.1*a.2=0 by linarith only [hu])).resolve_right hya.ne'
  have hr : d.v.R a.2 = 0 := by
    have hu := congrArg Prod.fst he
    have ha : (0,a.2) = a := Prod.ext hx.symm rfl
    unfold Perko.Chart.R
    rw [hg,neg_zero,zero_div,ha]
    exact hu
  have ht' : d.v.damping a.2 < 0 := by
    have hh : d.v.field.trace a < 0 := (d.trace m).trans_lt hs
    dsimp [Field.trace,Perko.Chart.field,Poly.dx,Poly.dy] at hh
    rw [hx] at hh
    simp only [damping,hg,mul_zero,zero_div,sub_zero]
    linarith only [hh]
  obtain ⟨t,hzero⟩ := damping_zero L
  let M := y L t
  have hM : 0 < M := hpos t
  have heq : d.v.d = -d.v.B*(0+M) := by
    change d.v.damping M = 0 at hzero
    simp only [damping,hg,mul_zero,zero_div,sub_zero] at hzero
    linarith only [hzero]
  have hprod : d.P*d.v.g = -d.v.B*0*M := by rw [hg]; ring
  have hu : M < a.2 := by
    have hh := ht'
    simp only [damping,hg,mul_zero,zero_div,sub_zero,heq] at hh
    by_contra! hf
    linarith only [hh,mul_le_mul_of_nonpos_left hf ht.le]
  obtain ⟨S⟩ := frame.nonempty_span L (hor_T d.v)
  have hlo : (L.z S.a).2 ≤ M := by simpa only [height] using S.lo t
  have hR := (restoring_signs L hpos S a hsur he).1 M ⟨hlo,hu⟩
  have hpoly : d.poly M = 0 := by rw [d.damping_roots heq hprod,sub_self,mul_zero]
  have hhi := ((d.positive hpoly hM.ne').mp hR).2
  have hn : d.N < 0 := lt_of_le_of_ne (not_lt.mp (mt d.Nsign.mp ht.not_gt)) d.Nnz
  have hj : 0 < d.v.j := line_intercept d hg
    ⟨lower_image d hM hn hb hsum (d.divpoly_roots heq hprod), (d.X_mono hM).trans hhi⟩
  have hc : d.v.C < 0 := by
    change p.q*(p.q*d.v.q-1) < 0
    apply mul_neg_of_pos_of_neg d.q
    linarith only [d.B_eq,ht,sub_pos.mp d.k]
  obtain ⟨b,hb,h⟩ := nodal_force hg hq hc hj ht hya hr ht'
  exact damping_below_force L hb.ne' (fun t => h _ (hpos t))

/-- In the node chart of an occupied strong sink, negative secondary
residue forces the mark strictly below both roots. -/
theorem larger_sink_below (d : Definite.Direction p) (hq : 1 < d.v.q)
    (ht : d.v.B < 0) (hb : p.β < 0)
    (hm : m ∈ p.field.marks) (hy : 0 < m.2) (hs : p.field.trace m < 0) :
    ∃ w : d.v.BothRoots, w.params.regular ∧ 0 < w.params.L ∧
      w.params.U < 0 ∧ 0 < w.params.V ∧
      0 < (w.change.map (d.change.map m)).2 ∧ (w.change.map (d.change.map m)).2 < 1 := by
  have hθ : p.θ < 0 := by
    apply neg_of_mul_neg_right _ d.k.le
    rw [d.coeff]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr ((sub_pos.mp d.k).trans hq)) (sq_pos_of_pos d.tpos)) ht)
      (sq_pos_of_pos d.det)
  have hsum := (larger_sink_roots d.A d.q d.k hθ hb hm hy hs).1
  have hg := larger_sink_nonline d hq ht hb hsum hm hy hs
  have hn : d.N < 0 := lt_of_le_of_ne (not_lt.mp (mt d.Nsign.mp ht.not_gt)) d.Nnz
  have hz := d.upper ((disk_marks p.field).subset_good hm) hy
  obtain ⟨Γ,hΓ⟩ := hm
  have hΓ' := d.change.nest hΓ
  have hm' : d.change.map m ∈ d.v.field.marks := ⟨_,hΓ'⟩
  rcases Perko.Chart.classify_roots hm' hz ht.ne (mul_ne_zero d.Ppos.ne' hg)
    (strict_damping hm' hz ht).ne' with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · let a := w.change.map (d.change.map m)
    have ha : a ∈ w.params.field.marks := ⟨_,w.change.nest hΓ'⟩
    have hu : 0 < a.2 := by rw [w.ordinate]; exact div_pos hz w.hs
    have hp := d.opposite_reg w hq.ne'
    have htr : 0 < w.params.field.trace a := by
      rw [w.trace,d.trace]
      exact div_pos_of_neg_of_neg hs (mul_neg_of_neg_of_pos ht w.hs)
    have hα : w.params.α < 0 := by
      rcases Params.sign_of_upper_mark hp hu ha with ⟨ht',_⟩|⟨ht',_⟩|⟨_,ha⟩
      · exact (htr.not_gt ht').elim
      · exact (htr.ne' ht').elim
      exact ha
    have hβ := d.signs w hn hb (Or.inr hα)
    exact (node_no_match hp hq (d.high_sign hq w) hα hβ.le
      ((Saddle.regular_nest hp hu).matched ha)).elim
  let v := w.params
  have hp := d.double_reg w hq.ne'
  have hL : 0 < v.L := by
    rw [d.double_L w]
    exact div_pos (mul_pos (sub_pos.mpr ((sub_pos.mp d.k).trans hq)) d.wpos)
      (mul_pos (sq_pos_of_pos d.Ppos) (sq_pos_of_neg ht))
  let a := w.change.map (d.change.map m)
  have hm : 0 < a.2 := by rw [w.ordinate]; exact div_pos hz w.hr
  have hc := w.change.nest hΓ'
  have htrace : v.field.trace a < 0 := by
    rw [w.trace,d.trace]
    exact div_neg_of_neg_of_pos hs (mul_pos (neg_pos.mpr ht) w.hr)
  have he := v.trace_at_zero hp a hc.2.1
  unfold DoubleParams.A at he
  have hs : 0 < (a.2-1)*(a.2-v.K) := by linarith only [he,mul_neg_of_neg_of_pos htrace hm]
  have hlo := lower_image d w.hrs hn hb hsum (d.divpoly_roots w.sum w.prod)
  have hz := d.double_zero w
  have hxy := d.X_mono w.hrs
  obtain ⟨k,hk,hi,ho⟩ := d.double_values w
  obtain ⟨g,_⟩ := v.graph_of_nest hp hm hc
  rcases mul_pos_iff.mp hs with H | H
  · have hK := sub_pos.mp H.2
    obtain ⟨_,hw⟩ := g.high_active hp.1 hK
    have hv := g.V_neg hp.1 (hw.bot.trans_lt hw.start).le hK
    have hpos := (d.positive hz.2 (w.hr.trans w.hrs).ne').mp (by
      linarith only [ho,mul_neg_of_pos_of_neg hk hv])
    have hx := (d.positive hz.1 w.hr.ne').mpr ⟨hlo,hxy.trans hpos.2⟩
    have hy' := pos_of_mul_pos_right (hi.symm ▸ hx) hk.le
    exact ((g.high_secondary_obstruction hp hq hK).1.not_gt hy').elim
  have hK := sub_neg.mp H.1
  obtain ⟨_,hw⟩ := g.low_active hp.1 hK
  have hv := g.U_neg hp.1 hK (hw.stop.trans_le hw.top).le
  have hr := (d.negative hz.1 w.hr.ne' hlo).mp (hi ▸ mul_neg_of_pos_of_neg hk hv)
  have he' := (d.negative hz.2 (w.hr.trans w.hrs).ne' (hlo.trans hxy)).mpr (hr.trans hxy)
  have hv' := pos_of_mul_pos_right (ho.symm ▸ neg_pos.mpr he') hk.le
  exact ⟨w,hp,hL,hv,hv',hm,hK⟩

theorem larger_sink_count (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (hd : 0 < disc p) (ht : p.θ < 0) (hb : p.β < 0)
    (hy : 0 < m.2) (hs : p.field.trace m < 0) :
    ¬ 3 ≤ (p.field.nest m).encard := by
  by_cases hm : m ∈ p.field.marks
  swap
  · have he : p.field.nest m = ∅ := not_nonempty_iff_eq_empty.mp hm
    simp [he]
  obtain ⟨d,_,hQ,hB⟩ := larger_node hA hq hk hd ht
  obtain ⟨w,hp,hL,_,hv,ha,hh⟩ := larger_sink_below d hQ hB hb hm hy hs
  rw [d.change.nest_count m, w.change.nest_count (d.change.map m)]
  exact DoubleParams.Below.count hp hQ hL hv ha hh
end
end ChamberInputs
