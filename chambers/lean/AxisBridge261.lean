import AxisJoin261

/-! Two simultaneous alignments identify the horizontal
strata and the positive oblique strata. -/
open Set
noncomputable section
namespace Chambers.AxisThree
open Chambers.Affine Chart Wheel
variable {z w : Data}

def H (s : ℝ) : Data := ⟨2,1,1,2,s⟩
def B (s : ℝ) : Data := ⟨1/2,1/2,2,3/2,s⟩
def C (s : ℝ) : Data := ⟨1/2,1/2,-2,3/2,s⟩
def bridge : Data := ⟨1/4,3/4,3,9/4,-3/2⟩

theorem hgood {s : ℝ} (hs : s ≠ 0) : (H s).Good := by norm_num [H,Data.Good,hs]
theorem bgood {s : ℝ} (hs : s ≠ 0) : (B s).Good := by norm_num [B,Data.Good,hs]
theorem cgood {s : ℝ} (hs : s ≠ 0) : (C s).Good := by norm_num [C,Data.Good,hs]

theorem first_frame : Pushes ((2,-1),(2,1)) (-1,-1) ((H 1).F 1) (bridge.F (1/2)) := by
  refine ⟨by norm_num [determinant,wedge],?_⟩
  intro q; ext <;> simp [pairH,ext_apply,act,hom,H,bridge,Data.F,rect] <;> ring

theorem second_frame : Pushes ((1/2,-1/2),(3/2,1/2)) (-1/2,-1/2) ((B 1).F 0) ((B (-1)).F 0) := by
  refine ⟨by norm_num [determinant,wedge],?_⟩
  intro q; ext <;> simp [pairH,ext_apply,act,hom,B,Data.F,rect] <;> ring

theorem first : JoinedIn U (H 1).chosen (B (-1)).chosen := by
  have he := (H 1).node_join (hgood one_ne_zero) (d:=1) (by norm_num [H]) (by norm_num [H])
  have hk : bridge.Good := by norm_num [bridge,Data.Good]
  have hf := bridge.node_join hk (d:=1/2) (by norm_num [bridge]) (by norm_num [bridge])
  have hj := first_frame.joined (by norm_num [determinant,wedge]) he.source_mem
  exact (he.symm.trans (hj.trans hf)).trans (Data.connect hk (bgood (by norm_num))
    (by norm_num [Data.Match,B,bridge]))

theorem second : JoinedIn U (B 1).chosen (B (-1)).chosen := by
  have he := (B 1).node_join (bgood one_ne_zero) (d:=0) (by norm_num [B]) (by norm_num [B])
  have hf := (B (-1)).node_join (bgood (by norm_num)) (d:=0) (by norm_num [B]) (by norm_num [B])
  exact he.symm.trans ((second_frame.joined (by norm_num [determinant,wedge]) he.source_mem).trans hf)

def flip (z : Data) : Data := {z with s := -z.s}

theorem differs (z : Data) : reflect z.chosen = (flip z).chosen := by
  funext i
  fin_cases i <;> simp [reflect,Data.chosen,Data.F,Data.high,flip,rect,div_neg]

theorem turn (h : JoinedIn U z.chosen w.chosen) : JoinedIn U (flip z).chosen (flip w).chosen := by
  rw [←differs,←differs]
  exact (h.map reflect_cont.continuousOn).mono (by rintro _ ⟨x,hx,rfl⟩; exact (reflect_U _).mpr hx)

theorem lower : JoinedIn U (H (-1)).chosen (B 1).chosen := by
  simpa [H,B,flip] using turn first

end Chambers.AxisThree