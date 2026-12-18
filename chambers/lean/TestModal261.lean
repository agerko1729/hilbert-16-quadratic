import TestSafe261
import TestSides261
open Set
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Offset (Raw)
open FourCycles.Focus.General (R K mode Quad D4_formula)
variable {p : Raw} {m : Plane}

def model (p : Raw) (m : Plane) : Quad :=
  let u := m.1 / m.2
  let v := Real.sqrt (det p.make m) / m.2
  ⟨p.q,(p.B+(1-2*p.q)*u)/v,((p.q-1)*u^2-p.B*u+p.C)/v^2,0,1,-u/v⟩

theorem modal (ht : tr p.make m=0) (hd : 0<det p.make m) (hy : m.2 ≠ 0) :
    mode (field p.make) m = model p m := by
  let u := m.1 / m.2
  let v := Real.sqrt (det p.make m) / m.2
  have hv : v ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hd).ne' hy
  have hr : R (field p.make) m = u := by
    simp [tr,Raw.make] at ht
    simp [R,field,FourCycles.Poly.dx,Raw.make,u]
    field_simp; linarith only [ht]
  have hk : K (field p.make) m = v := by
    rw [K,FourCycles.Confinement.freq,field_det]
    simp [field,FourCycles.Poly.dx,Raw.make,v]
  change mode (field p.make) m=⟨p.q,(p.B+(1-2*p.q)*u)/v,((p.q-1)*u^2-p.B*u+p.C)/v^2,0,1,-u/v⟩
  unfold mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,
    FourCycles.Focus.General.back,FourCycles.Focus.General.frame,hr,hk]
  simp [FourCycles.Focus.General.original,field,Raw.make]
  repeat' constructor
  all_goals field_simp <;> ring

theorem positive (h : cone p) (hz : vel p.make m=0) (hm : 0 < m.2)
    (ht : tr p.make m=0) (hd : 0<det p.make m) : 0<Hopf.first p.make m := by
  obtain ⟨ha,hb⟩ := (back hz hm).eigenvalues m
  simp only [act_id,add_neg_cancel] at ha hb
  have hc := normal (p:=p) hm
  have hdet := hb.symm ▸ hd
  have he := hc.positive ((pack hz).symm ▸ h) (ha.trans ht) hdet
  rw [Hopf.first,hc.osc_eq (ha.trans ht) hdet] at he
  rw [Hopf.first,modal ht hd hm.ne']
  have hv : osc (recenter p m) = model p m := by
    unfold osc model ratio height
    rw [hb]; rfl
  rwa [hv] at he

end Chambers.Tests
