import OppNest261
import FractionForce261
import FenceCircuit261
import FenceLoop261
open Set
noncomputable section
namespace Chambers.Opposite
open Chambers.Affine
open Chambers.Offset (form)
open FourCycles (DoubleParams)

def other (p : DoubleParams) : DoubleParams := ⟨p.q,p.C,p.K⁻¹,p.e/p.K,p.j/p.K^2⟩
def frame (p : DoubleParams) : Matrix2 := ((p.K⁻¹,0),(0,p.K⁻¹))
variable {p : DoubleParams}

theorem flip (hk : p.K ≠ 0) (hq : 1+2*p.q ≠ 0) :
    Pushes (frame p) 0 (p.K⁻¹ • form p) (form (other p)) := by
  constructor
  · simp [frame,determinant,wedge,hk]
  intro z
  simp only [ext_apply,pairH,smul_zero,add_zero,smul_hom]
  ext <;> simp [frame,other,form,act,hom] <;> field_simp <;> ring

theorem exclude {G : Set Plane} {m : Plane} (hp : p.opposite) (hw : Fraction.Shape (other p))
    (hz : (field (form p)).eval m = 0) (hm : m.2 < 0)
    (hg : (field (form p)).PeriodicOrbit G) (hc : FourCycles.Surrounds G m) : False := by
  let A := clockChange (form p) p.K⁻¹ (inv_ne_zero hp.1.ne)
  let B := (flip hp.1.ne hp.2.2.2.2).conjugacy
  have he := B.equilibrium (A.equilibrium hz)
  have hh := B.periodic (A.periodic hg)
  have hs := FourCycles.Conjugacy.surrounds_map B.map (FourCycles.Conjugacy.surrounds_map A.map hc)
  have ht : 0 < (B.map (A.map m)).2 := by
    change 0 < (act (frame p) m+0).2
    simpa [act,frame,mul_comm] using mul_pos_of_neg_of_neg (by simpa only [one_div] using one_div_neg.mpr hp.1 : p.K⁻¹ < 0) hm
  let u := B.map (A.map m)
  let I := B.map '' (A.map '' G)
  change (field (form (other p))).eval u = 0 at he
  change (field (form (other p))).PeriodicOrbit I at hh
  change FourCycles.Surrounds I u at hs
  rw [Offset.form_field] at he hh
  obtain ⟨z,hz',hn,⟨t,hT,hper⟩,hI⟩ := hh
  exact hw.no_loop ⟨z,hz',hn,t,hT,hper⟩ (hI.symm ▸ hs) he ht

def cage (p : DoubleParams) : Fence.Data :=
  ⟨⟨p.q,1,p.C,-(1+p.K),p.e,p.j,-(p.K/(1+2*p.q))⟩,8,(1+p.K)/(1+2*p.q),1/8⟩

theorem dual (p : DoubleParams) : (cage p).dual.p.make = reflect (form p) := by
  funext i; fin_cases i <;> simp [Fence.Data.dual,cage,Offset.Raw.make,reflect,form]

def mirror : Matrix2 := ((-1,0),(0,1))
theorem back (p : DoubleParams) :
    Pushes mirror 0 ((-1:ℝ) • (cage p).p.make) (form p) := by
  constructor
  · norm_num [mirror,determinant,wedge]
  intro z
  simp only [ext_apply,pairH,smul_zero,add_zero,smul_hom]
  ext <;> simp [mirror,form,act,hom,cage,Offset.Raw.make] <;> ring

theorem existence {m : Plane} (h : Fence.Model (cage p) m) (he : (zeros (cage p).p.make).Finite) :
    ∃ G, (field (form p)).PeriodicOrbit G := by
  obtain ⟨G,hg,_⟩ := h.loop he
  exact ⟨_,(back p).conjugacy.periodic ((clockChange _ (-1) (by norm_num)).periodic hg)⟩

theorem circuit_free (h : (cage p).Ready)
    (he : ∀ z, vel (cage p).p.make z = 0 → 0 < det (cage p).p.make z) :
    ¬circuit (form p) := by
  intro hx
  apply Fence.no_circuit h (by norm_num [cage]) he
  have hh := (back p).inverse.orbital.carry_circuit hx
  simpa using reverse_circuit hh

end Chambers.Opposite
