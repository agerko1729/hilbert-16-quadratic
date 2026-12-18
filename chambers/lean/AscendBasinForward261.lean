import AscendBasinForever261
import AscendBasinTrack261

/-! Outward velocity ordering across an affine zero preserving
family prevents any interior-network contact at the mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open Chambers.Affine
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {f : Coeff} {m : Plane}

theorem safe_forward (s : Stack p m) (h : model p∈U) (ht : p.field.trace m<0)
    (he : zeros f=zeros (model p)) (hp : Node.Focus (jac f m)) (hu : 0<(jac f m).1.2)
    (hw : ∀ q,0≤wedge (vel f q) (vel (model p) q)) : Wheel.Safe f m := by
  let M := Id2
  let u := -m
  let g := change M u f
  have hi : Affine.determinant M=1 := by simp [M,Affine.determinant,wedge,Id2]
  have ho : act M m+u=0 := by rw [act_id,add_neg_cancel]
  have hg : Pushes M u f g := change_spec _ _ _ (hi.trans_ne one_ne_zero)
  have hs : Pushes M u (model p) (Turn.central p m) := Turn.translate s.low.zero
  have hm : m∈zeros f := he.symm ▸ (evalu p m).symm.trans s.low.zero
  have hr := Wheel.rotor_push hm hp hg ho (by rwa [hi,one_mul])
  have hd : 0<det g 0 := by
    have hf := hp
    rw [Node.Focus,trace_jac,determinant_jac] at hf
    rw [←ho,(hg.eigenvalues _).2]
    linarith only [hf,sq_nonneg (tr f m)]
  apply Wheel.Safe.pull hg
  rw [ho]
  intro K hK hS
  have hsur (r : Plane) : ∃ q,act M q+u=r := hg.conjugacy.map.surjective r
  have hj : Wheel.Follows (Turn.central p m) g K := by
    constructor
    · intro r _ he'
      obtain ⟨q,rfl⟩ := hsur r
      change _∈zeros (Turn.central p m)
      rw [Wheel.frame_zeros hs,←he,←Wheel.frame_zeros hg]
      exact he'
    intro r _
    obtain ⟨q,rfl⟩ := hsur r
    rw [hg.forward,hs.forward,act_wedge,hi,one_mul]
    exact hw q
  obtain ⟨ha,hb,hc⟩ := slopes s h ht
  obtain ⟨t⟩ := saturated s ha.ne' hb.ne hc
  have he := (regular_iff _).mp h
  exact t.forever (hK.guard hr hd) hS (rotor s.good s.low.pos) hj
    (centered_finite s.low.zero (fun hn => he (.inr (.inl hn))) (fun z hz hj => he (.inl ⟨z,hz,.inl hj⟩)))

end Chambers.Ascend.Basin