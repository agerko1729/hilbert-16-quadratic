import SctSource261
import SctAlone261
import TestedGerm261

/-! The signed three-direction sector about the origin.
    The horizontal fold test is affine covariant. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (key)
open Chart (shear offset process)
variable {f g : Coeff} {A : Matrix2}

def project (f : Coeff) : RChart := Tests.chart (Binest.raw (process f))

structure Face (f : Coeff) : Prop where
  level : f 9=0
  mixed : f 10≠0
  vertical : f 5≠0
  height : 0<f 7
  positive : Range (project f)

def Sector (f : Coeff) := ∃ A g, 0<determinant A ∧ Pushes A 0 f g ∧ Face g
def Generic (f : Coeff) := ∃ A g, 0<determinant A ∧ Pushes A 0 f g ∧ Face g ∧ key g≠0

theorem Generic.sector (h : Generic f) : Sector f := by
  obtain ⟨A,g,ha,hb,hc,_⟩ := h
  exact ⟨_,_,ha,hb,hc⟩

theorem Generic.pull (h : Generic g) (hp : Pushes A 0 f g) (hd : 0<determinant A) : Generic f := by
  obtain ⟨M,k,hM,hk,hc,he⟩ := h
  have hu := hp.comp hk
  simp only [act_zero,add_zero] at hu
  exact ⟨_,_,by rw [det_comp];exact mul_pos hM hd,hu,hc,he⟩

theorem Sector.pull (h : Sector g) (hp : Pushes A 0 f g) (hd : 0<determinant A) : Sector f := by
  obtain ⟨M,k,hM,hk,hc⟩ := h
  have hu := hp.comp hk
  simp only [act_zero,add_zero] at hu
  exact ⟨_,_,by rw [det_comp];exact mul_pos hM hd,hu,hc⟩

namespace Face
variable (h : Face f)
include h

theorem pushes : Pushes (shear f) (offset f) f (process f) :=
  change_spec _ _ _ (Chart.shear_direct h.mixed).ne'

theorem spec : field (process f)=(project f).field := by
  exact (congrArg field (Binest.make_raw (Chart.processed h.mixed h.level)).symm).trans (Tests.spec _)

theorem tilt (hc : key f≠0) : (project f).B≠0 := by
  let g := process f
  have hp := h.pushes
  have hq : g 3*f 10=f 3 := by
    apply mul_left_cancel₀ h.mixed
    have he := congrArg Prod.fst (hp.boundary (1,0))
    simp [shear,act,hom,h.level] at he
    linear_combination he
  have hb : g 4*(f 10)^2=f 4*f 10+f 11*(f 10-2*f 3) := by
    have he := congrArg Prod.fst (hp.boundary (1,1))
    have hk := congrArg Prod.fst (hp.boundary (-1,1))
    simp [shear,act,hom,h.level] at he hk
    linear_combination (he-hk)/2-2*f 11*hq
  exact left_ne_zero_of_mul (hb.trans_ne (right_ne_zero_of_mul hc))

theorem sector : Sector f := ⟨Id2,f,id_pos,by simpa [change_id] using change_spec Id2 0 f id_pos.ne',h⟩
theorem generic (hc : key f≠0) : Generic f :=
  ⟨Id2,f,id_pos,by simpa [change_id] using change_spec Id2 0 f id_pos.ne',h,hc⟩

theorem near : ∀ᶠ g in 𝓝 f, g 9=0 → Face g := by
  have hp : ContinuousAt process f := by
    apply change_contAt (M:=shear) (v:=offset) _ _ continuousAt_id (Chart.shear_direct h.mixed).ne'
    · unfold shear;fun_prop
    have hh (i : Fin 12) : ContinuousAt (fun g : Coeff => g i) f := (continuous_apply i).continuousAt
    exact ((hh 8).sub (((hh 7).mul (hh 11)).div (hh 10) h.mixed)).prodMk (hh 7)
  have hc (i : Fin 12) : ContinuousAt (fun g => process g i) f :=
    (continuous_apply i).continuousAt.comp hp
  have hg (i : Fin 12) : ContinuousAt (fun g : Coeff => g i) f := (continuous_apply i).continuousAt
  filter_upwards [(hg 10).eventually_ne h.mixed,(hg 5).eventually_ne h.vertical,
    (hg 7).eventually_const_lt h.height,(hc 3).eventually_const_lt h.positive.pos,
    (hc 3).eventually_lt_const h.positive.small,(hc 5).eventually_const_lt h.positive.top,
    (hc 6).eventually_const_lt h.positive.base] with g h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₀
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Face

theorem Sector.witness (h : Sector f) :
    ∃ (A : Matrix2) (u : Plane) (c : RChart), 0<determinant A ∧ Pushes A u f (Perturb.coefficients c.field) ∧ Range c ∧ 0<u.2 := by
  obtain ⟨A,g,hA,hg,hf⟩ := h
  have hp := hg.comp hf.pushes
  rw [act_zero,zero_add,←Perturb.coefficients_field (process g),hf.spec] at hp
  exact ⟨_,_,project g,by rw [det_comp];exact mul_pos (Chart.shear_direct hf.mixed) hA,hp,hf.positive,hf.height⟩

theorem Generic.witness (h : Generic f) :
    ∃ (A : Matrix2) (u : Plane) (c : RChart), 0<determinant A ∧ Pushes A u f (Perturb.coefficients c.field) ∧ Range c ∧ 0<u.2 ∧ c.B≠0 := by
  obtain ⟨A,g,hA,hg,hf,hc⟩ := h
  have hp := hg.comp hf.pushes
  rw [act_zero,zero_add,←Perturb.coefficients_field (process g),hf.spec] at hp
  exact ⟨_,_,project g,by rw [det_comp];exact mul_pos (Chart.shear_direct hf.mixed) hA,hp,hf.positive,hf.height,hf.tilt hc⟩

end Chambers.Sct
