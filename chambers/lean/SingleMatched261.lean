import SingleBank261
import SingleHub261
import SingleNudge261
open Set
noncomputable section
namespace Chambers.Flank.Well
variable {v w : Well}
theorem Stream.central (h : v.Stream) :
    JoinedIn Twin.Pair.mixed v.boat (Well.central v.g).boat := by
  obtain ⟨k,he⟩ := center h.unit
  obtain ⟨l,hl,h₁,h₂,h₃⟩ := k.wing he (by norm_num : |(1:ℝ)|=1)
  rw [one_mul] at h₂
  change l.g=v.g at hl
  rcases lt_trichotomy 0 v.A with hp|hp|hp
  · exact (Arch.connected h h₁ hp h₂ hl.symm).trans h₃.symm
  · obtain ⟨r,hr,hr₁,hr₂,hr₃⟩ := h.toInlet.wing hp.symm (by norm_num : |(1:ℝ)|=1)
    rw [one_mul] at hr₂
    exact hr₃.trans ((Arch.connected hr₁ h₁ hr₂ h₂ (hr.trans hl.symm)).trans h₃.symm)
  obtain ⟨r,hr,hr₁,hr₂,hr₃⟩ := k.wing he (by norm_num : |(-1:ℝ)|=1)
  exact (Hub.connected h hr₁ hp (by linarith only [hr₂]) hr.symm).trans hr₃.symm

theorem Stream.matches (h : v.Stream) (k : w.Stream) (he : v.g=w.g) :
    JoinedIn Twin.Pair.mixed v.boat w.boat := by
  have hu := h.central
  rw [he] at hu
  exact hu.trans k.central.symm
end Chambers.Flank.Well