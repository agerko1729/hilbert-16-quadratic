import TrinePath261
import VacantCover261
import ChartLower261

/-! All vacant fields with three sources and three
directions, including those with foci. -/
open Set
noncomputable section
namespace Chambers.Trine
open Chambers.Affine Wheel Chart FourRoots
variable {f : Coeff}

def data (w : Row) (t : ℝ) : Data := ⟨w.k,-w.x,-w.u,-w.y,w.v,t*w.a-w.T w.x⟩

theorem row (w : Row) (t : ℝ) : (data w t).row w.a=w := by simp [data,Data.row]
theorem value (w : Row) (t : ℝ) : (data w t).m=t*w.a := by unfold Data.m Data.N data Row.T;ring
theorem equal (w : Row) (h : w.Shape) (t : ℝ) : (data w t).F w.a=w.form t := by
  rw [Data.F,row,value,mul_div_cancel_right₀ _ h.angle]

theorem good (w : Row) (h : w.Shape) (t : ℝ) (hs : w.allUp t) : (data w t).Good := by
  refine ⟨h.high,neg_lt_neg h.h₁,neg_lt_neg h.h₂,neg_pos.mpr h.h₃,h.h₄,?_,?_⟩
  · have he := mul_neg_of_neg_of_pos h.hx hs.1
    rw [Row.p,h.rate h.hx.ne] at he
    exact sub_pos.mpr (sub_neg.mp he)
  have he := mul_pos h.h₄ hs.2
  rw [Row.r,h.rate h.h₄.ne'] at he
  rw [show (data w t).U₂ (data w t).v=w.T w.v-t*w.a by unfold Data.U₂ Data.N data Row.T;ring]
  exact he

theorem reduce (hf : f ∈ U) (hc : Form f) (hr : profile f = (3,1,3,0)) :
    ∃ w : Data, ∃ a ≠ (0:ℝ), w.Good ∧ w.F a=f := by
  have ht : Triple (profile f) := .inl hr
  have ha := triple_ne hf ht hc
  have hl := (ht.count hf).2.1
  have hk : 1 < f 3 := by rcases hc.tags with h|h;omega;exact h.1
  obtain ⟨p,hp,q,hq,r,hs,h₁,h₂⟩ := FourRoots.ordered hc ha (congrArg (fun w => w.2.2.1) hr)
  have hr : r ∈ marks f := ⟨hs.1,hs.2.1⟩
  obtain ⟨hy,hv⟩ := FourRoots.middle hc ha hk hp hq hr h₁ h₂
  obtain ⟨w,hw,_,h₃,_,h₄,he⟩ := FourRoots.extract hc ha hk ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩ hr h₁ hy hv
  have hu : w.allUp (f 4) := by rw [Row.allUp,h₃,h₄,he];exact ⟨hp.2.2,hs.2.2⟩
  exact ⟨data w _,w.a,hw.angle,good w hw _ hu,(equal w hw _).trans he⟩

theorem reached (hf : f ∈ U) (ho : NoOrbit f) (hr : profile f = (3,1,3,0)) : Row.Reached f := by
  obtain ⟨ha,hl,_⟩ := (show Triple (profile f) from .inl hr).count hf
  have hd : leadingTag f ≠ -2 := by omega
  obtain ⟨_,_,_,_,hj⟩ := Chart.normalize hf ha hd
  obtain ⟨w,a,hn,hw,he⟩ := reduce hj.target_mem (form hf ha hd) ((Duet.joined_profile hj).symm.trans hr)
  rw [←he] at hj
  exact (hw.reached hn hj.target_mem (Duet.Hyper.vacancy hj ho)).along hj

theorem cover : VacantCover (3,1,3,0) 2 := by
  refine ⟨![Row.witness 1,Row.witness (-1)],?_⟩
  intro f ho hr
  rcases reached f.property ho hr with he|he
  · exact ⟨0,he⟩
  exact ⟨1,he⟩

theorem sources : (vacantRow (3,1,3,0)).encard = 2 := by
  apply cover.count
  intro i;fin_cases i
  · exact Chart.entries_all 26
  exact Chart.entries_all 27

theorem sinks : (vacantRow (3,1,0,3)).encard = 2 := by
  apply cover.reverse.count
  intro i;fin_cases i
  · exact Chart.entries_all 18
  exact Chart.entries_all 19

end Chambers.Trine