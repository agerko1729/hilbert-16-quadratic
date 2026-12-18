/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberBranchBridge.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefBranches261
import StrandRefLoopMass261

/-!
The simultaneous step needs no constraint on negative roots. Prove
the strict affine inequalities for its normalized moments and the
decrease of both barriers under the indicated coefficient velocities.
The physical interpretation of the step is separate.
-/

open FourCycles Set Filter MeasureTheory ChamberAscent ChamberPressure
open ChamberBranches ChamberLoopGeometry
open scoped Topology
noncomputable section
namespace ChamberBranchBridge

variable {p : Params} {w : ℝ → ℝ} {Γ : Orbit} {c : ChamberRight.Homoclinic p} {P : ℝ → ℝ} {r : ℝ}

section

/-- Mass is normalized without any restriction on the negative roots. -/
structure Unit (p : Params) (w : ℝ → ℝ) where
  σ : ℝ
  pos : 0 < σ
  m : ℝ
  d : ℝ
  S : ℝ
  row : ChamberAscent.Row p.q p.A (fun y => σ*w y) 1 m d S
  moment : Identity p.q p.A p.α p.β p.θ 1 m d S

def unit {M m d S : ℝ} (h : Row p.q p.A w M m d S) (i : Identity p.q p.A p.α p.β p.θ M m d S)
    (hM : 0 < M) : Unit p w :=
  ⟨M⁻¹,inv_pos.mpr hM,m/M,d/M,S/M,Normalize.row h hM,Normalize.moment i hM⟩

variable {u : ChamberLoopGeometry.Data Γ c} (i : Unit p u.orbit) (o : Unit p u.loop)

theorem diff : Row p.q p.A (u.χ o.σ i.σ) 0 (o.m-i.m) (o.d-i.d) (o.S-i.S) := by
  have h := o.row.diff i.row 1 1
  have he : combo (fun y => o.σ*u.loop y) (fun y => i.σ*u.orbit y) 1 1 = u.χ o.σ i.σ := by
    ext y; unfold combo ChamberLoopGeometry.Data.χ; ring
  rw [he] at h
  simpa only [one_mul,sub_self] using h

theorem diffI : Identity p.q p.A p.α p.β p.θ 0 (o.m-i.m) (o.d-i.d) (o.S-i.S) := by
  have h := o.moment
  have g := i.moment
  unfold Identity at h g ⊢
  linear_combination h - g

theorem dichotomy (ha : p.admissible) : o.m < i.m ∨ o.S < i.S := by
  rcases lt_or_ge o.m i.m with h|h
  · exact Or.inl h
  exact Or.inr (sub_neg.mp (unweighted ha.2.1.1 (by linarith only [ha.2.1.2.1]) (diff i o)
    (u.ascent o.pos) (sub_nonneg.mpr h)))

theorem ascent (ha : p.admissible) (b₀ c₀ : ℝ) (hc : 0 < c₀) :
    ∃ t j : ℝ, -(b₀+c₀*i.S)+t*i.m+j=0 ∧ 0 < -(b₀+c₀*o.S)+t*o.m+j := by
  rcases dichotomy i o ha with h|h
  · let t := (1+c₀*(o.S-i.S))/(o.m-i.m)
    have he : t*(o.m-i.m)=1+c₀*(o.S-i.S) := div_mul_cancel₀ _ (sub_neg.mpr h).ne
    exact ⟨t,b₀+c₀*i.S-t*i.m,by ring,by linarith only [he]⟩
  exact ⟨0,b₀+c₀*i.S,by ring,by linarith only [mul_lt_mul_of_pos_left h hc]⟩

theorem moments : ChamberLoopBarrier.Moments p.q p.A (u.χ o.σ i.σ) := by
  have h := diff i o
  exact ⟨h.nrm.1,h.nrm.2,h.reg.1,h.smooth.1,h.ave.1⟩

theorem pressure (ha : p.admissible) :
    ChamberLoopBarrier.Pressure p.q p.A p.α p.β p.θ (u.χ o.σ i.σ) := by
  have hz := ha.2.1.2.2.2
  have hq := ha.2.1.2.1
  have hA := p.A_gt ha
  have h := diff i o
  refine ⟨ha.2.2.1,hz.trans ha.2.2.2.1,hz.le,ha.2.1.1,by linarith only [hq],?_,?_⟩
  · have hk : 0 < 1-p.q := by linarith only [hq]
    linarith only [hq,mul_lt_mul_of_pos_left hA hk]
  rw [h.ave.2,h.smooth.2,h.reg.2]
  have hi := diffI i o
  unfold Identity at hi
  linarith only [hi]

theorem mixture (ha : p.admissible) (hh : ChamberCoercive.Large p.q p.A)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) :
    ∃ t ∈ Icc (0:ℝ) 2, 0 < o.d-i.d-t*(o.S-i.S) := by
  obtain ⟨t,ht,hm⟩ := u.mixture hh ha.2.1.2.2.2 hr hn o.pos (moments i o) (pressure i o ha)
  have h := diff i o
  rw [h.smooth.2,h.reg.2] at hm
  exact ⟨t,ht,by linarith only [hm]⟩

end

section

open ChamberLoopBarrier (b₁ dA dminus)
open ChamberCoercive (eta)

variable {u : ChamberLoopGeometry.Data Γ c} (i : Unit p u.orbit) (o : Unit p u.loop)

def factor (p : Params) := (1+p.A)/p.A
def amp (p : Params) := factor p*p.α
def freq (p : Params) (t : ℝ) :=
  factor p*eta p.q p.A p.α p.β t*b₁ p.q p.A p.α p.β p.θ/dA p.q p.A

theorem coeff (h : p.admissible) : 0 < dminus p.q p.A ∧ 0 < dA p.q p.A := by
  have hk : 0 < 1-p.q := by linarith only [h.2.1.2.1]
  have hA := h.1
  have hq := h.2.1.1
  have hu := p.A_gt h
  have ht : 0 < (1-p.q)*p.A-(1+p.q) := by
    linarith only [mul_lt_mul_of_pos_left hu hk,h.2.1.2.1]
  have hp : 0 < p.q*(1-p.q) := by positivity
  have hv : 0 < p.q*(1+p.q) := by positivity
  have hl : 0 < dminus p.q p.A := by
    rw [dminus,sub_pos,div_lt_div_iff₀ hp hv]
    linarith only [mul_pos hq ht]
  refine ⟨hl,hl.trans_le ?_⟩
  unfold dminus dA; gcongr <;> linarith

private theorem steering {a b c t D B μ v w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ t) (hD : 0 < D)
    (h : B*μ=b*v+a*D*w) (hh : 0 < v-t*w) :
    0 < (c*(a*D/(a*D+t*b))*B/D)*μ-c*a*w := by
  have he : 0 < a*D+t*b := by positivity
  have hf : (c*(a*D/(a*D+t*b))*B/D)*μ-c*a*w=c*a*b*(v-t*w)/(a*D+t*b) := by
    field_simp
    linarith only [h]
  rw [hf]
  positivity

theorem finite_step (ha : p.admissible) (t : ℝ) (ht : 0 ≤ t) (h : 0 < o.d-i.d-t*(o.S-i.S)) :
    0 < freq p t*(o.m-i.m)-amp p*(o.S-i.S) := by
  have he : 0 < factor p := div_pos (add_pos zero_lt_one ha.1) ha.1
  have ha' := ha.2.2.1
  have hb := ha.2.1.2.2.2.trans ha.2.2.2.1
  obtain ⟨h₁,h₂⟩ := coeff ha
  have hi := diffI i o
  unfold Identity at hi
  rw [mul_zero,add_zero] at hi
  have h' := steering ha' (mul_pos hb h₁) he ht h₂ hi h
  simpa only [freq,eta,amp,mul_assoc] using h'

theorem drive_eq (ha : p.admissible) (t : ℝ) :
    ChamberCoercive.drive p.q p.A (p.α+p.β) p.θ (eta p.q p.A p.α p.β t)=
      (p.α+p.β)/(1+p.A)+p.k*p.θ-freq p t := by
  have hk : 0 < 1-p.q := by linarith only [ha.2.1.2.1]
  have hq := ha.2.1.1
  have hD := (coeff ha).2
  have hA := ha.1
  unfold ChamberCoercive.drive ChamberCoercive.num ChamberCoercive.loss ChamberCoercive.k Params.k freq factor b₁
  field_simp
  ring

def Maintains (p : Params) (t : ℝ) : Prop :=
  ∀ (a K : ℝ → ℝ) (x : ℝ), a x=p.A → K x=p.α+p.β →
    HasDerivAt a (ChamberCoercive.step p.q p.A) x →
    HasDerivAt K ((p.α+p.β)/(1+p.A)+p.k*p.θ-freq p t) x →
    deriv (fun y => ChamberCoercive.R p.q (a y) (K y) 0 p.θ) x < 0 ∧
    ∀ B τ, ChamberCoercive.Higher p.q p.A p.θ B →
      ChamberCoercive.R p.q p.A p.α p.β p.θ ≤ B → τ ≤ ChamberCoercive.time p.q p.θ B →
      deriv (fun y => a y^τ*ChamberCoercive.R p.q (a y) (K y) 0 p.θ) x < 0

theorem barrier (ha : p.admissible) (hh : ChamberCoercive.Large p.q p.A)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) (hΓ : Γ ⊆ upperHalfPlane)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) : Maintains p t := by
  have hz := ha.2.1.2.2.2
  have hα := ha.2.2.1
  have hβ := hz.trans ha.2.2.2.1
  let u := eta p.q p.A p.α p.β t
  intro a K x hax hkx hA hK
  rw [←drive_eq ha t] at hK
  constructor
  · have hd := ChamberCoercive.rate (q := p.q) (a := a) (K := K) (x := x)
      (θ := p.θ) (u := u) (τ := 0) (by rwa [hax]) (by rwa [hax]) (by rwa [hax,hkx])
    simp only [Real.rpow_zero,one_mul,zero_mul,zero_div,zero_sub,hax,hkx] at hd
    rw [hd.deriv]
    have hq := hh.q0
    have hk : 0 < ChamberCoercive.k p.q := by unfold ChamberCoercive.k; linarith only [hh.q1]
    have hc : 0 < ChamberCoercive.C p.q := by
      unfold ChamberCoercive.C ChamberCoercive.c ChamberCoercive.m ChamberCoercive.U
      positivity
    have h₁ := (ChamberCoercive.physical hh hz hα hβ hr hΓ hn.le).2.1
    have hR : 0 < ChamberCoercive.R p.q p.A (p.α+p.β) 0 p.θ := by
      simpa only [ChamberCoercive.R,add_zero] using (div_pos hz hc).trans_le h₁
    obtain ⟨hm,hD⟩ := coeff ha
    have h₀ := ht.1
    have hA₀ := ha.1
    have hu : 0 < u := by unfold u eta; positivity
    exact mul_neg_of_pos_of_neg hR (neg_neg_of_pos (by unfold ChamberCoercive.loss; positivity))
  exact fun _ _ hB hcap hτ => ChamberCoercive.decreases hh hz hα hβ hr hΓ hn.le hB hcap ht.1 ht.2 hτ hax hkx hA hK

def Motion (t : ℝ) : Prop :=
  0 < o.d-i.d-t*(o.S-i.S) ∧
  (∀ b₀ : ℝ, ∃ j : ℝ, -(b₀+amp p*i.S)+freq p t*i.m+j=0 ∧
    0 < -(b₀+amp p*o.S)+freq p t*o.m+j) ∧ Maintains p t

theorem move (ha : p.admissible) (hh : ChamberCoercive.Large p.q p.A)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) :
    ∃ t ∈ Icc (0:ℝ) 2, Motion i o t := by
  have hu : Γ ⊆ upperHalfPlane := by
    rw [←u.same]
    rintro _ ⟨y,rfl⟩
    exact u.d.pos y
  obtain ⟨t,ht,hs⟩ := mixture i o ha hh hr hn
  have hf := finite_step i o ha t ht.1 hs
  refine ⟨t,ht,hs,?_,barrier ha hh hr hn hu ht⟩
  exact fun b₀ => ⟨b₀+amp p*i.S-freq p t*i.m,by ring,by linarith only [hf]⟩

end

section

open ChamberLoopBarrier (rpos mass first)

theorem upper_mean {n : ℝ} (o : Unit p w) (hs : OneSwitch n (fun y => o.σ*w y)) :
    o.m < n := by
  obtain ⟨hi,ho,a,b,ha,hab,hb,hp⟩ := hs
  let f := fun y => o.σ*w y
  let F := fun y => n*mass p.q f y-first p.q f y
  have hc (y : ℝ) : F y=(n-y)*ChamberLoopBarrier.r p.q y*f y := by unfold F first mass; ring
  have h₁ : ∀ y ∈ Ioi 0, 0 ≤ F y := by
    intro y hy
    rw [hc]
    rcases le_or_gt y n with h|h
    · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (rpos hy).le) (hi y ⟨hy,h⟩)
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (rpos hy).le) (ho y h)
  have h₂ : ∀ y ∈ Ioo a b, 0 < F y := by
    intro y hy
    rw [hc]
    exact mul_pos (mul_pos (sub_pos.mpr (hy.2.trans_le hb)) (rpos (ha.trans_lt hy.1))) (hp y hy)
  have hg := o.row.nrm.1.const_mul n
  have hm := o.row.ave.1
  have hd := pos_integral (d := F) (hg.sub hm) h₁ ha hab h₂
  unfold F f at hd
  rw [integral_sub hg hm,integral_const_mul,o.row.nrm.2,o.row.ave.2,mul_one] at hd
  exact sub_pos.mp hd

theorem means {u : ChamberLoopGeometry.Data Γ c} (i : Unit p u.orbit) (o : Unit p u.loop) :
    0 < i.m ∧ i.m < p.A+u.n ∧ o.m < p.A+u.n := by
  let l := p.A-u.d.low
  let b := p.A+u.d.high
  have hl : 0 < l := ChamberBranches.bottom u.inner
  have hb : l < b := by unfold l b; linarith only [u.inner.pos,u.upper.pos]
  have ht : b ≤ p.A+u.n := by unfold b; linarith only [u.switch.1.1]
  have hp (y : ℝ) (hy : y ∈ Ioo l b) : 0 < i.σ*u.orbit y := by
    exact mul_pos i.pos (Patch.pos (fun _ hx => ChamberRight.Interior.positive u.inner hx)
      (fun _ hx => ChamberRight.Regular.positive u.upper.datum u.hp hx) hy)
  have hn (y : ℝ) : 0 ≤ i.σ*u.orbit y := mul_nonneg i.pos.le (nonneg u y)
  have hh : OneSwitch (p.A+u.n) (fun y => i.σ*u.orbit y) := by
    refine ⟨fun y _ => hn y,?_,l,b,hl.le,hb,ht,hp⟩
    intro y hy
    have h : y ∉ Ioo l b := fun h => (ht.trans_lt hy).not_gt h.2
    have he : u.orbit y=0 := Patch.outside u.inner.pos u.upper.pos h
    simp only [he,mul_zero,le_refl]
  refine ⟨?_,upper_mean i hh,upper_mean o (u.scaled (τ := i.σ) o.pos).1⟩
  rw [←i.row.ave.2]
  apply pos_integral i.row.ave.1 _ hl.le hb
  · exact fun y hy => mul_pos (mul_pos (rpos (hl.trans hy.1)) (hp y hy)) (hl.trans hy.1)
  exact fun y hy => mul_nonneg (mul_nonneg (rpos hy).le (hn y)) hy.le

theorem of_bundle {l a b : ℝ} (ha : p.admissible)
    (v : Bundle p (fun y => 1*w y) l a b) : Nonempty (Unit p w) := by
  have hp : ChamberCollision.Basic p := ⟨ha.1,ha.2.1.1,by linarith only [ha.2.1.2.1]⟩
  obtain ⟨M,m,d,S,hR,hI⟩ := v.integral hp (by linarith only [ha.2.1.2.1])
  have he : Row p.q p.A (E v.f v.g) M m d S := by rwa [v.same]
  have hm := ChamberLoopMass.strong ha v.pair he
  simp only [one_mul] at hR
  exact ⟨unit hR hI hm⟩

def Result (u : ChamberLoopGeometry.Data Γ c) : Prop :=
  0 < ChamberCoercive.step p.q p.A ∧
  ∃ i : Unit p u.orbit, ∃ o : Unit p u.loop,
    (0 < i.m ∧ i.m < p.A+u.n ∧ o.m < p.A+u.n) ∧
    (∀ b₀ c₀ : ℝ, 0 < c₀ → ∃ t j : ℝ,
      -(b₀+c₀*i.S)+t*i.m+j=0 ∧ 0 < -(b₀+c₀*o.S)+t*o.m+j) ∧
    (ChamberCoercive.Large p.q p.A → 16*p.A^2 ≤ p.q*(p.A+u.n)^2 ∧
      ∃ t ∈ Icc (0:ℝ) 2, Motion i o t)

theorem with_data (u : ChamberLoopGeometry.Data Γ c) (ha : p.admissible) (hC : 0 < p.C)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1) : Result u := by
  obtain ⟨i⟩ := of_bundle ha (ChamberBranches.orbit u hr hn zero_lt_one)
  obtain ⟨o⟩ := of_bundle ha (positive_loop u ha hC zero_lt_one)
  have h := pressure i o ha
  have hA : 0 < ChamberCoercive.X p.q p.A := by
    unfold ChamberCoercive.X ChamberCoercive.k
    linarith only [h.Apos]
  refine ⟨div_pos hA (add_pos zero_lt_one ha.1),i,o,means i o,ascent i o ha,?_⟩
  intro hh
  exact ⟨(u.far hh ha.2.1.2.2.2 h.apos h.bpos hr hn).1,move i o ha hh hr hn⟩

/-- One physical return and a monotone outer loop. In the large-A
case the mixture step and barrier estimates use only the explicit
coefficient bounds, with no ordinate or moment hypotheses. -/
theorem physical (hp : p.indefinite) {z : Plane}
    (heq : p.field.eval z=0) (hsink : p.field.trace z<0) (hy : 0 < z.2)
    (hsur : Surrounds Γ z) (hr : ReturnAt p.field Γ P r) (hn : deriv P r=1)
    (c : ChamberRight.Homoclinic p) (hc : ∀ x ∈ Γ, x.2 ∈ Ioo (p.A-c.M) (p.A+c.h)) :
    ∃ u : ChamberLoopGeometry.Data Γ c, Result u := by
  have hm : p.field.attractingFocus z := by
    obtain ⟨y,hy',hmv,⟨T,hT,hper⟩,hg⟩ := hr.periodic
    let L : Loop p.field := ⟨y,hy',hmv,T,hT,hper⟩
    exact ⟨enclosed_good (L:=L) (hg.symm ▸ hsur) heq,hsink⟩
  have hΓ := ChamberCollision.sink_cycle (Confinement.horiz p) hm hsur hr.periodic
  obtain ⟨u⟩ := positive_link hp hm hy hΓ hr hn hc
  have ha := (ChamberHigh.indefinite_sink hp hm hy hΓ hr hn.le).1
  exact ⟨u,with_data u ha hp.2.1 hr hn⟩

end

end ChamberBranchBridge
