import SctCovers261
import LineInvariant261

/-! Dichotomy for two occupied orbits and three directions.
    This reduction does not assume there is only one mark. -/
open Set
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Perturb (coefficients)
variable {u : Plane} {f g : Coeff} {A : Matrix2} {c : RChart}

def Positive (f : Coeff) := ∃ (A : Matrix2) (u : Plane) (c : RChart),
  0<determinant A ∧ Pushes A u f (coefficients c.field) ∧ Range c ∧ 0<u.2

def reverse (f : Coeff) := reflect (-f)
def N : Matrix2 := ((-1,0),(0,1))
def other (c : RChart) : RChart := ⟨c.q,-c.B,c.C,-c.d,c.e,c.j,-c.g⟩

theorem det_N : determinant N= -1 := by simp [N,determinant,wedge]
theorem action_N (u : Plane) : act N u=(-u.1,u.2) := by simp [N,act]
theorem other_push (c : RChart) : Pushes N 0 (-(coefficients c.field)) (coefficients (other c).field) := by
  apply Binest.push_vel (by rw [det_N];norm_num)
  intro p
  rw [add_zero,action_N,←coeff,←coeff]
  ext <;> simp [action_N,other,raw,Offset.Raw.make,vel,hom]; ring

theorem negate_push (hp : Pushes A u f g) : Pushes A u (-f) (-g) := by
  apply Binest.push_vel hp.nonsingular
  intro p
  rw [←neg_one_smul ℝ f,←neg_one_smul ℝ g,vel,vel,smul_hom,smul_hom,act_scale]
  exact congrArg ((-1:ℝ) • ·) (hp.forward p)

theorem switch (hA : 0<determinant A) (hp : Pushes A u f (coefficients c.field))
    (hq : 0<c.q) (hk : c.q<1) (hc : 0<c.C) (hv : c.g<0) (hy : 0<u.2) :
    Positive (reverse f) := by
  have hm := mirror_push (reverse f)
  rw [show reflect (reverse f)= -f from reflect_twice _] at hm
  have h := (hm.comp (negate_push hp)).comp (other_push c)
  simp only [act_zero,zero_add,add_zero,action_N] at h
  refine ⟨_,_,other c,?_,h,⟨hq,hk,hc,neg_pos.mpr hv⟩,hy⟩
  rw [det_comp,det_comp,det_N,show determinant mirror2= -1 by simp [mirror2,determinant,wedge]]
  linarith only [hA]

theorem ordinate (hp : Pushes A u f g) (hd : 0<determinant A) (hr : Wheel.Rotor f)
    (hg : Chart.Rect g) : 0<u.2 := by
  let p := act (inv A) (1,0)
  have hv : act A p=(1,0) := act_inv _ _ hp.nonsingular
  have hn : p≠0 := by intro e;rw [e,act_zero] at hv;exact zero_ne_one (congrArg Prod.fst hv)
  have he := hp.derivative 0
  rw [act_zero,zero_add] at he
  have ht := mul_pos hd (hr.rot _ hn)
  unfold Wheel.initial at ht
  rw [←act_wedge,←act_comp A (jac f 0) p,←he,act_comp,hv] at ht
  simpa [act,jac,wedge,hg.1,hg.2.2.1,hg.2.2.2.1] using ht

theorem middle (h : f∈U) (hr : Wheel.Rotor f) (ha : angularTag f=3) (hl : leadingTag f=0) :
    ∃ (A : Matrix2) (u : Plane) (c : RChart),
    0<determinant A ∧ Pushes A u f (coefficients c.field) ∧ 0<c.q ∧ c.q<1 ∧ 0<c.C ∧ 0<u.2 := by
  have hk : leadingTag f≠ -2 := by rw [hl];norm_num
  obtain ⟨A,u,hd,hp,hj⟩ := Chart.normalize h ha hk
  have hg := Chart.form h ha hk
  have hi : ¬badInfinity f := fun he => (regular_iff _).mp h (.inr (.inl he))
  have ht := (Node.Elliptic.direct_tags hp hi hd).1
  have hz := hg.tags.resolve_right (by rw [←ht,hl];norm_num)
  let c := Tests.chart (Binest.raw (Chart.transform f))
  have he : coefficients c.field=Chart.transform f := by
    rw [←coeff];exact Binest.make_raw hg.1
  exact ⟨A,u,c,hd,he.symm ▸ hp,hz.1,hz.2.1,hz.2.2.1,ordinate hp hd hr hg.1⟩

theorem sides (h : f∈U) (hr : Wheel.Rotor f) (ha : angularTag f=3) (hl : leadingTag f=0)
    (hv : 1<(field f).cycles.encard) : Positive f ∨ Positive (reverse f) := by
  obtain ⟨A,u,c,hd,hp,hq,hk,hc,hy⟩ := middle h hr ha hl
  rcases lt_trichotomy 0 c.g with hpos|h₀|hneg
  · exact .inl ⟨A,u,c,hd,hp,⟨hq,hk,hc,hpos⟩,hy⟩
  · have he : Line.flat (coefficients c.field) := by rw [←coeff];exact ⟨h₀.symm,rfl,rfl⟩
    rw [hp.conjugacy.cycle_count] at hv
    exact ((he.unique (hp.regular.mpr h)).not_gt hv).elim
  exact .inr (switch hd hp hq hk hc hneg hy)

theorem Positive.covers (h : Positive f) (hf : f∈U) (hs : Node.Source f 0)
    (hl : leadingTag f=0) (ho : (sizes f 0).2=2) : Base.access f := by
  obtain ⟨A,u,c,hd,hp,hc,hy⟩ := h
  exact hc.covers hy hp hd hf ⟨hs.1,hs.2.1,hs.2.2.2⟩ hl hs.2.2.1 ho

end Chambers.Sct
