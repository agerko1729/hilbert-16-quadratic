import RockTest261
import AscendBasinPhase261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
def mark:Plane:=(-1,1)
def raw (q B C d τ:ℝ):Raw:=
  let e:=B-2*C-1-τ-d
  ⟨q,B,C,1+2*q-B+τ,e,1+q+τ-C-e,1⟩
def fieldAt (q B C d τ:ℝ):=(raw q B C d τ).make
@[simp] theorem zero:vel (fieldAt q B C d τ) mark=0:=by
  ext <;> simp [fieldAt,mark,vel,hom,raw,Raw.make];ring
@[simp] theorem trace:tr (fieldAt q B C d τ) mark=τ:=by
  simp [fieldAt,mark,tr,raw,Raw.make];ring
@[simp] theorem determinant:det (fieldAt q B C d τ) mark=d:=by
  simp [fieldAt,mark,det,raw,Raw.make];ring
theorem good (ht:τ^2<4*d):mark∈(field (fieldAt q B C d τ)).good:=by
  refine ⟨(field_eval ..).trans zero,?_⟩
  rwa [field_trace,field_det,trace,determinant]
open FourCycles.Focus.General (mode Quad slice D4_formula D6_slice phase)
def oscillator (q B C d:ℝ):Quad:=⟨q,(B+2*q-1)/Real.sqrt d,(C+B+q-1)/d,0,1,1/Real.sqrt d⟩
theorem frequency:FourCycles.Confinement.freq (field (fieldAt q B C d 0)) mark=Real.sqrt d:=by
  simp [FourCycles.Confinement.freq,field_det,determinant]
theorem core (hd:0<d):mode (field (fieldAt q B C d 0)) mark=oscillator q B C d:=by
  let f:=field (fieldAt q B C d 0)
  have ha:FourCycles.Focus.General.R f mark= -1:=by
    simp [FourCycles.Focus.General.R,f,field,fieldAt,raw,Raw.make,mark,FourCycles.Poly.dx]
  have hb:FourCycles.Focus.General.K f mark=Real.sqrt d:=by
    unfold FourCycles.Focus.General.K
    rw [frequency]
    simp [f,field,fieldAt,raw,Raw.make,mark,FourCycles.Poly.dx]
  have hc:FourCycles.Focus.General.original f=⟨q,B,C,0,1,0⟩:=rfl
  change mode f mark=_
  have hn:=Real.sqrt_pos.mpr hd
  simp only [mode,FourCycles.Focus.General.poly,FourCycles.Focus.General.frame,
    FourCycles.Focus.General.back,ha,hb,hc,FourCycles.Focus.General.wave,oscillator]
  generalize hw:Real.sqrt d=w at *
  have he:w^2=d:=hw ▸ Real.sq_sqrt hd.le
  rw [←he]
  congr 1 <;> (try dsimp) <;> field_simp <;> ring
theorem first (hd:0<d):Hopf.first (fieldAt q B C d 0) mark=
    ((1+2*q+B)*(q+(C+B+q-1)/d)-(1+2*q))/Real.sqrt d:=by
  rw [Hopf.first,core hd,D4_formula]
  simp only [oscillator]
  field_simp; ring
end Chambers.Rock.Reef