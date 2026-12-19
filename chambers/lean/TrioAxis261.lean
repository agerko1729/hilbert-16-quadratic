import TrioDown261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles Confinement One.Stable Ascend
open Offset (Raw)
open Chambers.Affine (sizes)
open Bautin (model)
variable {p:Params} {m:Plane}

open Chambers.Affine
open FourCycles.Oblique (NegativeFrame)
variable (s:NegativeFrame p)
def frame : Matrix2:=let w:=Oblique.matrix p s.r;((w.a,w.c),(w.b,w.d))
def other : Raw:=rawOf s.v
def tilt := Oblique.chart p s.r
theorem frame_pos : 0<Affine.determinant (frame s):=by
  have hh:=Oblique.matrix_det p s.r
  rw [abs_of_neg s.det] at hh
  have ht:0<(Oblique.matrix p s.r).det:=by rw [hh];exact neg_pos.mpr s.det
  simpa only [frame,Affine.determinant,Affine.wedge,Perko.Mat.det,mul_comm] using ht
theorem placed (z:Plane): act (frame s) z+Oblique.shift p s.r=tilt s z:=
  Oblique.matrix_chart p s.r z
theorem push : Pushes (frame s) (Oblique.shift p s.r) (model p) (other s).make:=by
  apply Binest.push_vel (frame_pos s).ne'
  intro z
  rw [placed,←field_eval,other,spec_raw,←field_eval,model_field]
  exact (Oblique.raw_velocity p s.r s.root s.det.ne z).trans (Oblique.matrix_lin p s.r _).symm
theorem transformed (he : m∈p.field.good) (hy:0<m.2) (ht:p.field.trace m<0) (hc:2≤(p.field.nest m).encard):
    many (other s) (tilt s m):=by
  have hz:vel (model p) m=0:=by rw [←field_eval,model_field];exact he.1
  refine ⟨Oblique.ordinate_mark_pos p s.r s.root s.det.ne he hy,?_,?_,?_⟩
  · rw [←placed,(push s).forward,hz,act_zero]
  · rw [←field_trace,other,spec_raw];exact (Oblique.raw_trace p s.r s.det.ne m).trans_lt ht
  rw [←placed,←(push s).sizes_eq,sizes,model_field]
  exact hc
theorem other_pos (hu:model p∈U) (he : m∈p.field.good) (hy:0<m.2)
    (ht:p.field.trace m<0) (hc:2≤(p.field.nest m).encard):0<Oblique.G p s.r:=
  strictLow ((push s).joined (frame_pos s) hu).target_mem (transformed s he hy ht hc) s.Bpos s.Qlow s.score
end Chambers.Trident