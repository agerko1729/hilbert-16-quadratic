import Unfold261
import BautinPlane261
import PivotRay261

/-! In the normalized Bautin family the radial cubic describes
the nonzero affine equilibria. Its double roots correspond exactly
to zero determinants when infinity is regular. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
variable {a p : Plane} {s : ℝ}

def F (a : Plane) : Coeff :=
  ![0,0,1,a.1,2*a.2,1-a.1,0,-1,0,a.2,5-2*a.1,-a.2]

def P (a p : Plane) := Binary.cubic a.1 (3*a.2) (3*(2-a.1)) (-a.2) p.1 p.2
def D (a p : Plane) := Binary.turn a.1 (3*a.2) (3*(2-a.1)) (-a.2) p.1 p.2

theorem origin (a : Plane) : vel (F a) 0 = 0 ∧ tr (F a) 0 = 0 ∧ det (F a) 0 = 1 ∧
    (jac (F a) 0).1.2 = -1 := by simp [F,vel,hom,tr,det,jac]

theorem leading (a : Plane) : leadResultant (F a) = BautinBands.resultant a.1 a.2 := by
  simp [leadResultant,Binary.resultant,BautinBands.resultant,F]

theorem angular (a : Plane) : delta (F a) = BautinBands.angular a.1 a.2 := by
  simp [delta,Binary.delta,BautinBands.angular,BautinBands.disc,F]; ring

theorem atInfinity (h : a.2 ≠ 0) :
    ¬badInfinity (F a) ↔ BautinBands.angular a.1 a.2 ≠ 0 ∧ BautinBands.resultant a.1 a.2 ≠ 0 := by
  rw [infinity_regular_iff,angular,←leading]
  constructor
  · rintro ⟨hl,hd⟩
    refine ⟨hd,fun he => ?_⟩
    have hv := (Binary.proportional_of_no_common ((leading_criterion _).mp hl) he).2.1
    simp [F] at hv
    exact h (by linear_combination -hv)
  rintro ⟨hd,hl⟩
  exact ⟨(leading_polynomial _).mpr (.inl hl),hd⟩

theorem criterion (a : Plane) :
    BautinBands.radial a.1 a.2 = 0 ↔ ∃ p : Plane, p ≠ 0 ∧ P a p = 0 ∧ D a p = 0 := by
  have he : BautinBands.radial a.1 a.2 = Binary.delta a.1 (3*a.2) (3*(2-a.1)) (-a.2) := by
    unfold BautinBands.radial BautinBands.disc Binary.delta
    ring
  rw [he,Binary.delta_eq_zero_iff]
  constructor
  · rintro ⟨x,y,hn,ha,hb⟩
    refine ⟨(x,y),?_,ha,hb⟩
    intro he; exact hn.elim (fun h => h (congrArg Prod.fst he)) (fun h => h (congrArg Prod.snd he))
  rintro ⟨p,hp,ha,hb⟩
  exact ⟨p.1,p.2,not_and_or.mp (fun ⟨hx,hy⟩ => hp (Prod.ext hx hy)),ha,hb⟩

theorem radial_value (a p : Plane) : P a p = Collar.dot p (vel (F a) p) := by
  simp [P,Binary.cubic,Collar.dot,vel,hom,F];ring

theorem radial_derivative (a p : Plane) : D a p =
    Collar.dot (perp p) (vel (F a) p) + Collar.dot p (act (jac (F a) p) (perp p)) := by
  simp [D,Binary.turn,Binary.quad,Collar.dot,perp,vel,hom,F,act,jac];ring

theorem estimates (hz : vel (F a) p=0) : P a p=0 ∧ D a p = -det (F a) p*Affine.sq p := by
  have he : act (jac (F a) p) p = perp p := by
    have hs : act (jac (F a) p) p = (2:ℝ) • vel (F a) p + perp p := by
      ext <;> simp [act,jac,vel,hom,F,perp] <;> ring
    simp [hs,hz]
  have hv := act_wedge (jac (F a) p) p (perp p)
  rw [he,determinant_jac,wedge_perp] at hv
  rw [radial_value,radial_derivative,hz]
  constructor
  · simp [Collar.dot]
  simp only [wedge,perp,Collar.dot,Prod.fst_zero,Prod.snd_zero] at hv ⊢
  linear_combination -hv

theorem obtain_zero (hl : LeadingRegular (F a)) (hn : p ≠ 0) (hr : P a p = 0) :
    ∃ s : ℝ, s ≠ 0 ∧ vel (F a) (s • p) = 0 := by
  let v := hom (F a) p 0
  have he : wedge (perp p) v = 0 := by
    rw [radial_value] at hr
    simp [wedge,perp,v,hom,F,vel,Collar.dot] at hr ⊢
    linear_combination -hr
  have hp : perp p ≠ 0 := by
    intro h
    have ht := wedge_perp p
    simp [h,wedge] at ht
    exact (sq_pos hn).ne' ht.symm
  obtain ⟨s,hs⟩ := Equator.proportional hp he
  have hn' : s ≠ 0 := by rintro rfl; exact hl _ hn (by simpa [v] using hs)
  have ha (t : ℝ) : vel (F a) (t • p) = t^2 • v - t • perp p := by
    ext <;> simp [v,vel,hom,F,perp] <;> ring
  refine ⟨s⁻¹,inv_ne_zero hn',?_⟩
  rw [ha,hs,smul_smul,show s⁻¹^2*s=s⁻¹ by field_simp,sub_self]

theorem atFinite (hl : LeadingRegular (F a)) :
    SimpleZeros (F a) ↔ BautinBands.radial a.1 a.2 ≠ 0 := by
  constructor
  · intro hs he
    obtain ⟨p,hp,hr,hd⟩ := (criterion a).1 he
    obtain ⟨s,hn,hz⟩ := obtain_zero hl hp hr
    have hu : D a (s • p)=0 := by
      rw [show D a (s • p) = s^3*D a p by simp [D,Binary.turn,Binary.quad]; ring,hd,mul_zero]
    rw [(estimates hz).2] at hu
    exact mul_ne_zero (neg_ne_zero.mpr (hs _ hz)) (sq_pos (smul_ne_zero hn hp)).ne' hu
  intro hs p hz hd
  have hp : p ≠ 0 := by rintro rfl; rw [(origin a).2.2.1] at hd; exact one_ne_zero hd
  have hh := estimates hz
  exact hs ((criterion a).2 ⟨p,hp,hh.1,by rw [hh.2,hd,neg_zero,zero_mul]⟩)

theorem only (h : a.2 ≠ 0) (hz : vel (F a) p = 0) (ht : tr (F a) p=0) : p=0 := by
  have hx : p.1=0 := by simp [tr,F] at ht; linarith
  have hy := congrArg Prod.snd hz
  simp [vel,hom,F,hx,h] at hy
  exact Prod.ext hx hy

end Chambers.Bautin
