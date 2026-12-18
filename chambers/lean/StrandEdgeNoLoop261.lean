import StrandEdgeWork261

/-! At a saddle loop the two changes cancel.
    In the regime of the estimates their sum is positive. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
open Wire
variable {m:Plane} {j b t:ℝ}
namespace Stock
variable (h:Stock (decode v) B d u r N T Y) (hw:Well (decode v)) (hc:Crest v m)
include h hw hc
theorem excludes (s:Rail v m (-1) b) (w:Rail v m 1 b):False:=by
  obtain ⟨a,ha,he⟩:=s.crosses le_rfl (s.initial.trans_lt s.small) s.top
  obtain ⟨x,hx,hf⟩:=w.crosses le_rfl (w.initial.trans_lt w.small) w.top
  have h₁:=h.loss hw hc s ha.le he.ge
  have h₂:=h.loss hw hc w hx.le hf.ge
  have h₃:=h.profit hw hc s ha.le he
  have h₄:=gain w h.qp hf.le ⟨le_rfl,hx.le⟩ ⟨hx.le,le_rfl⟩ hx.le
  have h₅:run s 0+run w 0=0:=by rw [run,run,s.start,w.start];ring
  linarith only [h₁,h₂,h₃,h₄,h₅,mul_lt_mul_of_pos_left h.rules.ratio h.factor]

omit hc in
theorem no_circuit:¬circuit (F v):=by
  intro he
  obtain ⟨m,hk,hh⟩:=hw.curl he
  obtain ⟨z⟩:=hk.curve hw hh
  have hp:ChamberSingleLoop.Profile (decode v):=⟨hw.mode.2.2.1,hw.bound.1.2.1,hw.bound.2.1,hw.mode.2.1,hw.bound.2.2.1⟩
  obtain ⟨c,_,he,_⟩:=z.retime (ChamberSingleLoop.region hp z)
  exact h.excludes hw hk (Rail.of_knot c hk hw he (by norm_num)).some (Rail.of_knot c hk hw he (by norm_num)).some
end Stock
theorem clean (g:Domain z) (h:Stock (decode (tower z)) B d u r N T Y):Clean (tower z):=by
  have hd:Dry (tower z):=fun _ hy=>(h.dry hy).ne'
  exact ⟨g.proper hd,hd,h.no_circuit (g.proper hd).well⟩
end Edge
end Chambers.Sct.Jump.Fade
