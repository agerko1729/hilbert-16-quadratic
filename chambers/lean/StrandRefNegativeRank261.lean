/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberNegativeRank.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefNegativeMass261

/-!
Separate a negative-index neutral orbit from a simultaneous
upper loop. Shifting the pole index by one half uses the
centered pressure test with P=y and f=−y. The location
and mass of the switch need not be given.
-/
namespace ChamberNegativeRank
noncomputable section
open Set Filter MeasureTheory FourCycles
open ChamberRight ChamberBranches ChamberPressure ChamberLoopGeometry
open ChamberLoopBarrier ChamberAscent
open scoped Topology
variable {p : Params} {q A n y l u b M m S : ℝ} {w : ℝ → ℝ}

def shift (q : ℝ) := q+1/2

theorem shift_r (hy : 0 < y) : r (shift q) y*y=r q y := by
  unfold shift r
  rw [show -(2*(q+1/2))= -(2*q)-1 by ring,Real.rpow_sub_one hy.ne']
  field_simp

theorem shift_B : A*B (shift q) A y=A*y^(-(2*q))/(y-A) := by
  unfold shift B; rw [show 1-2*(q+1/2)= -(2*q) by ring]; ring

def total (q : ℝ) (w : ℝ → ℝ) := ∫ y in Ioi 0, mass q w y
def mean (q : ℝ) (w : ℝ → ℝ) := ∫ y in Ioi 0, first q w y
def residue (q A : ℝ) (w : ℝ → ℝ) := ∫ y in Ioi 0, pole (shift q) A w y

structure Measures (q A : ℝ) (w : ℝ → ℝ) : Prop where
  plain : IntegrableOn (mass q w) (Ioi 0)
  linear : IntegrableOn (first q w) (Ioi 0)
  centered : IntegrableOn (pole (shift q) A w) (Ioi 0)

/-- The pole response has strict sign when both moments vanish. -/
theorem rank (h : Measures q A w) (hl : -1/2 < q) (hu : q < 0)
    (T : Pattern A n w) (hm : total q w=0) (hv : mean q w=0) :
    0 < residue q A w := by
  have hz : weight (shift q) w (fun y => y) =ᵐ[volume.restrict (Ioi 0)] mass q w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    unfold weight mass
    rw [←shift_r (q:=q) hy]; ring
  have hd : ChamberAscent.moment (shift q) w (fun y => y) (fun y => -y)
      =ᵐ[volume.restrict (Ioi 0)] -first q w := by
    filter_upwards [hz] with y he
    unfold ChamberAscent.moment first
    rw [Pi.neg_apply,he]; ring
  have H : Balance (shift q) A w (fun y => y) (fun y => -y) :=
    ⟨by unfold shift; linarith only [hl],by unfold shift; linarith only [hu],
      fun y hy => hy,fun _ _ _ _ hh => hh,fun _ _ _ _ hh => neg_lt_neg hh,
      h.plain.congr hz.symm,(integral_congr_ae hz).trans hm,h.linear.neg.congr hd.symm,h.centered⟩
  rcases dichotomy H T with h|h
  · exact h
  rw [integral_congr_ae hd] at h
  simp only [Pi.neg_apply,integral_neg] at h
  unfold mean at hv
  linarith only [hv,h]


private theorem diff {i o a : ℝ → ℝ} (ho : IntegrableOn o (Ioi 0)) (hi : IntegrableOn i (Ioi 0))
    (s t : ℝ) (hd : ∀ x, a x=s*o x-t*i x) :
    IntegrableOn a (Ioi 0) ∧ (∫ y in Ioi 0, a y) =
      s*(∫ y in Ioi 0, o y)-t*(∫ y in Ioi 0, i y) := by
  rw [funext hd]
  refine ⟨(ho.const_mul s).sub (hi.const_mul t),?_⟩
  rw [integral_sub (ho.const_mul s) (hi.const_mul t),integral_const_mul,integral_const_mul]

private theorem combine {i o : ℝ → ℝ} (hi : Measures q A i) (ho : Measures q A o) (s t : ℝ) :
    let w := combo o i s t
    Measures q A w ∧ total q w=s*total q o-t*total q i ∧
      mean q w=s*mean q o-t*mean q i ∧ residue q A w=s*residue q A o-t*residue q A i := by
  let w := combo o i s t
  obtain ⟨ha,he⟩ := diff (a:=mass q w) ho.plain hi.plain s t (by intro y; unfold mass w combo; ring)
  obtain ⟨hb,hf⟩ := diff (a:=first q w) ho.linear hi.linear s t (by intro y; unfold first mass w combo; ring)
  obtain ⟨hc,hg⟩ := diff (a:=pole (shift q) A w) ho.centered hi.centered s t (by intro y; unfold pole w combo; ring)
  exact ⟨⟨ha,hb,hc⟩,he,hf,hg⟩

/-- Undivided Y pressure. The minus sign uses B′=−rK. -/
def response (q A b₀ c₀ : ℝ) (w : ℝ → ℝ) :=
  (b₀-2*q*c₀)*total q w - c₀*A*residue q A w


variable {c : Homoclinic p} {Γ : Orbit} {P : ℝ → ℝ} {r₀ : ℝ}

theorem comparison (d : Data Γ c) (hl : -1/2 < p.q) (hu : p.q < 0)
    (hi : Measures p.q p.A d.orbit) (ho : Measures p.q p.A d.loop)
    (h₀ : 0 < total p.q d.orbit) (h₁ : 0 < total p.q d.loop)
    (b₀ c₀ : ℝ) (hc : 0 < c₀)
    (he : mean p.q d.loop / total p.q d.loop = mean p.q d.orbit / total p.q d.orbit) :
    response p.q p.A b₀ c₀ d.loop / total p.q d.loop <
      response p.q p.A b₀ c₀ d.orbit / total p.q d.orbit := by
  let s := total p.q d.orbit
  let t := total p.q d.loop
  obtain ⟨hm,hz,hv,hr⟩ := combine hi ho s t
  have hT := d.ascent (τ:=t) h₀
  have hj : total p.q (combo d.loop d.orbit s t)=0 := by rw [hz]; unfold s t; ring
  have hh : mean p.q (combo d.loop d.orbit s t)=0 := by
    rw [div_eq_div_iff h₁.ne' h₀.ne'] at he
    rw [hv]; unfold s t; linarith only [he]
  have hs := rank hm hl hu hT hj hh
  rw [hr] at hs
  unfold s t at hs
  have H := mul_pos (mul_pos hc d.hp.1) hs
  rw [div_lt_div_iff₀ h₁ h₀]
  unfold response
  linarith only [H]


private theorem choose {a b h k M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hh : h/M=k/N → a/M<b/N) :
    ∃ t j : ℝ, a+t*h+j*M<0 ∧ 0<b+t*k+j*N := by
  have hx : ∃ t : ℝ, (a+t*h)/M<(b+t*k)/N := by
    by_cases h₁ : h/M=k/N
    · exact ⟨0,by simpa only [zero_mul,add_zero] using hh h₁⟩
    have hn : k/N-h/M ≠ 0 := sub_ne_zero.mpr (Ne.symm h₁)
    let t := (a/M-b/N+1)/(k/N-h/M)
    have he : t*(k/N-h/M)=a/M-b/N+1 := div_mul_cancel₀ _ hn
    refine ⟨t,?_⟩
    simp only [add_div,mul_div_assoc]
    linarith only [he]
  obtain ⟨t,ht⟩ := hx
  obtain ⟨j,h₁,h₂⟩ := exists_between ht
  exact ⟨t,-j,by linarith only [(div_lt_iff₀ hM).mp h₁],by linarith only [(lt_div_iff₀ hN).mp h₂]⟩


theorem measured (V : Bundle p w l u b) (hl : -1/2 < p.q) (hu : p.q < 0) : Measures p.q p.A w := by
  have hA := V.lo.trans V.sectionL
  have hL : 0 < shift p.q := by unfold shift; linarith only [hl]
  have hU : shift p.q < 1/2 := by unfold shift; linarith only [hu]
  obtain ⟨hf,hg⟩ := ChamberNegativeMass.branches V
  obtain ⟨hm,hv,_⟩ := smooth_moments (q:=p.q) (w:=E V.f V.g) V.lo (hf.sub hg) (fun _ ht => V.pair.outside ht)
  have he : pole (shift p.q) p.A w =
      fun y => pole (shift p.q) p.A V.f.H y-pole (shift p.q) p.A V.g.H y := by
    funext y
    nth_rw 1 [←V.same]; unfold pole E; ring
  rw [V.same] at hm hv
  refine ⟨hm,hv,?_⟩
  rw [he]
  exact (Branch.pole_range hA hL hU V.lo V.sectionL V.sectionU V.rise hf).sub
    (Branch.pole_range hA hL hU V.lo V.sectionL V.sectionU V.fall hg)

theorem orbit_mass (d : Data Γ c) (h : Measures p.q p.A d.orbit) :
    0 < total p.q d.orbit ∧ 0 < mean p.q d.orbit := by
  have hb := lt_add_of_pos_right p.A d.upper.pos
  have hs (y : ℝ) (hy : y ∈ Ioo p.A (p.A+d.d.high)) : 0 < mass p.q d.orbit y := by
    apply mul_pos (rpos (d.hp.1.trans hy.1))
    exact Patch.pos (fun _ hx => Interior.positive d.inner hx)
      (fun _ hx => Regular.positive d.upper.datum d.hp hx)
      ⟨(sub_lt_self _ d.inner.pos).trans hy.1,hy.2⟩
  have ht (y : ℝ) (hy : y ∈ Ioi 0) : 0 ≤ mass p.q d.orbit y :=
    mul_nonneg (rpos hy).le (ChamberBranches.nonneg d y)
  exact ⟨pos_integral h.plain ht d.hp.1.le hb hs,
    pos_integral h.linear (fun y hy => mul_nonneg (ht y hy) hy.le) d.hp.1.le hb
      (fun y hy => mul_pos (hs y hy) (d.hp.1.trans hy.1))⟩


/-- Both measures are finite and positive on the constant and linear
tests. A fixed positive Y coefficient can be combined with horizontal
constant and linear variations to give opposite signs. -/
def Result (d : Data Γ c) : Prop :=
  let J := total p.q
  let e := mean p.q
  let Y := response p.q p.A
  Measures p.q p.A d.orbit ∧ Measures p.q p.A d.loop ∧
  0 < J d.orbit ∧ 0 < J d.loop ∧ 0 < e d.orbit ∧ 0 < e d.loop ∧
  ∀ b₀ c₀ : ℝ, 0 < c₀ →
    (e d.loop/J d.loop=e d.orbit/J d.orbit →
      Y b₀ c₀ d.loop/J d.loop < Y b₀ c₀ d.orbit/J d.orbit) ∧
    ∃ v j : ℝ, Y b₀ c₀ d.loop+v*e d.loop+j*J d.loop<0 ∧
       0<Y b₀ c₀ d.orbit+v*e d.orbit+j*J d.orbit

theorem pair (d : Data Γ c) (hl : -1/2 < p.q) (hu : p.q < 0)
    (ht : 0 ≤ p.θ) (ha : 0 < p.α) (hr : ReturnAt p.field Γ P r₀) (hn : deriv P r₀=1) :
    Result d := by
  have hg : Γ ⊆ upperHalfPlane := by
    rw [←d.same]; rintro _ ⟨t,rfl⟩; exact d.d.pos t
  have hw := Negative.coefficients d.hp.1 hl hu ht ha hg hr hn
  let i := ChamberBranches.orbit d hr hn zero_lt_one
  let o := negative_loop d hl hu ht ha hr hn zero_lt_one
  have h₁ : Measures p.q p.A d.orbit := by simpa only [one_mul] using measured i hl hu
  have h₂ : Measures p.q p.A d.loop := by simpa only [one_mul] using measured o hl hu
  obtain ⟨hi,hj⟩ := orbit_mass d h₁
  obtain ⟨hp,_,_,ho,hk⟩ := ChamberNegativeMass.physical c hl hu (Negative.C hw) ha.le hw.2.2.2.1
  have hs : ChamberMassBridge.signed c hp = d.loop := by funext y; unfold ChamberMassBridge.signed Fits.signed; rw [one_mul]; rfl
  rw [hs] at ho hk
  refine ⟨h₁,h₂,hi,ho,hj,hk,?_⟩
  intro b₀ c₀ hc
  have h := comparison d hl hu h₁ h₂ hi ho b₀ c₀ hc
  exact ⟨h,choose ho hi h⟩


/-- A neutral return strictly inside the projection of a
monotone upper homoclinic. No moment equations, pressure
signs, clocks, or integrability requirements are inputs. -/
theorem physical (c : Homoclinic p) (hl : -1/2 < p.q) (hu : p.q < 0)
    (ht : 0 ≤ p.θ) (ha : 0 < p.α) (hr : ReturnAt p.field Γ P r₀) (hn : deriv P r₀=1)
    (hc : ∀ z ∈ Γ, z.2 ∈ Ioo (p.A-c.M) (p.A+c.h)) :
    ∃ d : Data Γ c, Result d := by
  obtain ⟨d⟩ := negative_link (c.bottom.trans c.positive) hl hu ht ha hr hn hc
  exact ⟨d,pair d hl hu ht ha hr hn⟩

#print axioms rank
#print axioms physical

end
end ChamberNegativeRank
