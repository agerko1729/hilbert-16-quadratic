import SingleFind261
import SingleForce261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed.Gear
variable {z : Gear}
theorem Live.ready (h : z.Live) (hx : z.data.Pure) (hw : z.Free) : JoinedIn Pair.mixed z.face stop := by
  by_cases hn : z.Node
  · exact h.arrives hn
  have ht := h.future hn
  have hh := across (Z:=z.drift) ht (fun _ _ => by unfold Gear.drift;dsimp;exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩)
    (fun s hs => by
      have hy := h.passes hw hs
      refine ⟨hy,?_⟩
      rcases hs.1.eq_or_lt with rfl|hs
      · rwa [z.start.2]
      exact h.pull (quiet hx) hs hy)
  rw [z.start.2] at hh
  exact hh.trans ((h.passes hw ⟨ht.le,le_rfl⟩).arrives h.finish)
theorem Live.reaches (h : z.Live) (hx : z.data.Pure) : JoinedIn Pair.mixed z.face stop := by
  by_cases hn : z.Node
  · exact h.arrives hn
  by_cases hw : z.Free
  · exact h.ready hx hw
  obtain ⟨t,ht,h₁,h₂⟩ := h.find hn hw
  have hh := across (Z:=z.roll) ht (fun _ _ => by unfold Gear.roll;dsimp;exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩)
    (fun s hs => by
      have hy := h₂ s hs
      refine ⟨hy,?_⟩
      rcases hs.1.eq_or_lt with rfl|hs
      · rwa [z.start.1]
      exact h.push (quiet hx) hs hy)
  rw [z.start.1] at hh
  have hy := h₂ t ⟨ht.le,le_rfl⟩
  exact hh.trans (hy.ready (h.push (quiet hx) ht hy) h₁)
end Chambers.Twin.Branch.Mixed.Gear