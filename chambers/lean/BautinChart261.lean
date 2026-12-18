import BautinShape261
import BautinFrame261

/-! The true marked third-order weak locus with simple affine
equilibria and regular infinity. The chart keeps the oscillator
frame and the mark in addition to the two canonical parameters. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
open FourCycles.Confinement (freq ZeroTrace)
open FourCycles.Focus.General (Quad wave R K D4 D6 D8)
variable {a p x : Plane} {f : Coeff} {r k w : ℝ}

def axisMatrix (x : Plane) (w : ℝ) := w⁻¹ • normMatrix x
theorem axis_negative (hx : x ≠ 0) (hw : w ≠ 0) : determinant (axisMatrix x w) < 0 := by
  rw [show determinant (axisMatrix x w) = -(w⁻¹^2*Affine.sq x) by
    simp [determinant,wedge,axisMatrix,normMatrix,Affine.sq]; ring]
  exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero (inv_ne_zero hw)) (sq_pos hx))

theorem normal_push (a : Plane) (hx : x ≠ 0) (hw : w ≠ 0) :
    Pushes (axisMatrix x w) 0 (core w (mode a x)) (w • F a) := by
  refine ⟨(axis_negative hx hw).ne,?_⟩
  intro q
  have hy (u) : act (axisMatrix x w) u = w⁻¹ • act (normMatrix x) u := by
    ext <;> simp [axisMatrix,act] <;> ring
  rw [core_motion,hy,act_add,act_scale,act_scale,normalization _ _ hx,ext_apply]
  simp only [smul_zero,add_zero,pairH,smul_hom,hy]
  ext <;> simp [hom,F,perp,act,normMatrix] <;> field_simp <;> ring

theorem good_iff (a : Plane) (hb : 0 < a.2*BautinBands.T a.1 a.2) :
    good (F a) ↔ a ∈ BautinBands.canonical := by
  have hh := atInfinity (left_ne_zero_of_mul hb.ne')
  constructor
  · rintro ⟨hi,hs⟩
    obtain ⟨ha,hl⟩ := hh.mp hi
    exact ⟨hb,ha,(atFinite (leading_of_good_infinity hi)).mp hs,hl⟩
  rintro ⟨_,ha,hd,hr⟩
  have hi := hh.mpr ⟨ha,hr⟩
  exact ⟨hi,(atFinite (leading_of_good_infinity hi)).mpr hd⟩

abbrev Mark := Coeff × Plane
abbrev Keys := Plane × Plane × ℝ × ℝ × ℝ × Plane

def Weak : Set Mark := {z | vel z.1 z.2=0 ∧ tr z.1 z.2=0 ∧ 0 < det z.1 z.2 ∧
  (jac z.1 z.2).1.2 < 0 ∧ Hopf.first z.1 z.2=0 ∧ Hopf.second z.1 z.2=0 ∧
  Hopf.third z.1 z.2 < 0 ∧ good z.1}

def data (z : Mark) : Keys :=
  (tag (osc z.1 z.2),axis (osc z.1 z.2),R (field z.1) z.2,K (field z.1) z.2,freq (field z.1) z.2,z.2)

def chart : Keys → Mark
  | (a,x,r,k,w,p) => (build p r k w (mode a x),p)

def domain (S : Set Plane) : Set Keys :=
  S ×ˢ {x : Plane | x ≠ 0} ×ˢ univ ×ˢ Iio 0 ×ˢ Ioi 0 ×ˢ univ

theorem chart_data {z : Keys} (hz : z ∈ domain BautinBands.canonical) :
    chart z ∈ Weak ∧ data (chart z) = z := by
  rcases z with ⟨a,x,r,k,w,p⟩
  rcases hz with ⟨ha,hx,_,hk,hw,_⟩
  change x ≠ 0 at hx
  change k < 0 at hk
  change 0 < w at hw
  let C := mode a x
  let f := build p r k w C
  have hd : Pushes (inv (mat r k)) p (core w C) f := build_spec hk.ne
  obtain ⟨hz,ht,h₀,hj,hr,he,hf,hm⟩ := shape_spec hd hw hk.ne
  have hc : good f := (push_iff hd).2 ((push_iff (normal_push a hx hw.ne')).1
    (smul_good hw.ne' ((good_iff a ha.1).2 ha)))
  have hs := (locus C).2 (show axis C ≠ 0 ∧ mode (tag C) (axis C)=C ∧
        0 < (tag C).2 * BautinBands.T (tag C).1 (tag C).2 by
      rw [show axis C=x from mode_axis _ _,show tag C=a from mode_tag _ hx]
      exact ⟨hx,rfl,ha.1⟩)
  constructor
  · change (f,p) ∈ Weak
    refine ⟨hz,ht,?_,?_,?_,?_,?_,hc⟩
    · rw [h₀]; positivity
    · rw [hj]; exact div_neg_of_pos_of_neg hw hk
    · change 8*D4 (osc f p)=0; rw [hm,hs.1,mul_zero]
    · change D6 (osc f p)=0; rw [hm,hs.2.1]
    change D8 (osc f p) < 0; rw [hm]; exact hs.2.2
  change data (f,p) = _
  simp only [data,hr,he,hf,hm,C,mode_axis,mode_tag _ hx]

theorem data_chart {z : Mark} (hz : z ∈ Weak) :
    data z ∈ domain BautinBands.canonical ∧ chart (data z) = z := by
  rcases z with ⟨f,p⟩
  obtain ⟨h₀,ht,hdet,hj,h₁,h₂,h₃,hg⟩ := hz
  have hs := Hopf.zeroTrace ht hdet
  let C := osc f p
  let k := K (field f) p
  let w := freq (field f) p
  have hw : 0 < w := hs.wpos
  have hk : k < 0 := by
    unfold k K
    apply div_neg_of_pos_of_neg hw
    simpa [field,FourCycles.Poly.dx,jac,add_comm,add_left_comm,add_assoc] using hj
  have hc : D4 C=0 := by simpa [Hopf.first,C] using h₁
  obtain ⟨hx,he,hb⟩ := (locus C).1 ⟨hc,h₂,h₃⟩
  have hr : build p (R (field f) p) k w (mode (tag C) (axis C)) = f := by
    rw [he]; exact recover h₀ hs
  have hu : good (core w (mode (tag C) (axis C))) := by
    apply (push_iff (build_spec (p:=p) (r:=R (field f) p) hk.ne)).1
    rwa [hr]
  have hf := (smul_iff hw.ne').1 (push_good (normal_push (tag C) hx hw.ne') hu)
  exact ⟨⟨(good_iff _ hb).1 hf,hx,mem_univ _,hk,hw,mem_univ _⟩,Prod.ext hr rfl⟩

end Chambers.Bautin
