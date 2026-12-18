import SpokeAccess261
open Set
noncomputable section
namespace Chambers.Flank
open Chambers.Affine
theorem display_ne {k l : ℕ} {x : Row} (h : profile x=(1,2,k,l)) (hs : k+l=2) (hn : sizes x 0=(2,2)) :
    ∃ (v:Well) (t:ℝ),v.p≠1 ∧ v.Full t ∧ JoinedIn U x.val (-v.F t) := by
  obtain ⟨p,m,n,hp,he,hr,hw,hj⟩ := enter h hs hn
  obtain ⟨q,r,s,hq,hl,ha,hb,hk,hz⟩ := hp.unit he hr hw
  obtain ⟨v,hv,he,hm,hn⟩ := unit_well hq ha hb
  let t := q.B
  change v.raw t=q at he
  have he' : v.F t=q.make := congrArg Offset.Raw.make he
  have hh := hq.gap
  rw [←he,v.terms hv.unit] at hh
  have ht : t^2<v.width := by unfold Well.width;dsimp only at hh;linarith only [hh]
  have hf := Well.fork hv (he.symm ▸ hl) (by rw [he,hm,hn];exact hq)
  have hu : v.p≠1 := by
    intro h
    apply hl
    rw [←he,hv.q,h]
  refine ⟨v,t,hu,⟨hv,ht,hf,he'.symm ▸ hk.target_mem,?_⟩,?_⟩
  · rw [hm,he'];exact hz
  rw [he']
  exact hj.trans (orient_joined (true,false) hk)
end Chambers.Flank

namespace Chambers.Spoke
open Chambers.Affine Wheel
variable {f g : Coeff} {K : Set Plane} {L : Plane → ℝ}
theorem contain (hg : Guard g K) (hr : RegularRim g K)
    (he : 0<tr g 0) (hd : 0<det f 0) (hs : 0<tr f 0)
    (hf : (zeros f).Finite) (hk : (zeros g).Finite)
    (ha : ∀p,vel f p=vel g p-L p • p)
    (hb : ∀p∈closure (Wheel.inner K),0≤L p) : Tests.At f 0 := by
  have hz : vel f 0=0 := by rw [ha,hg.toRotor.base,smul_zero,sub_zero]
  have hu : PartialTurn f g K := by
    intro p hp
    rw [ha,show wedge (vel g p) (vel g p-L p • p)=L p*spin g p by simp [wedge,spin];ring]
    exact mul_nonneg (hb p hp) (hg.closed_spin hp)
  have ha' := inward_rotor hg.toRotor he hz hd hs
    (Filter.Eventually.mono ((inner_open hg.finiteSize.isClosed).mem_nhds hg.origin) (fun _ hp => hu _ (subset_closure hp)))
  obtain ⟨z,hz',hw,_⟩ := hg.winds_within ha' ⟨hz,hd,hs⟩ hu hk
  have hh (p : Plane) (hp : p∈closure (Wheel.inner K)) (hv : vel f p=0) : p=0 := by
    by_contra hn
    have hpos := hr.strict hg hp hn
    rw [ha] at hv
    rw [spin,sub_eq_zero.mp hv,wedge_scale₂,wedge_fixed,mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨G,hG,hp⟩ := hz'.loop hf (fun _ hp hv => hz'.outside (hh _ (hw hp) hv ▸ hp))
  exact ⟨hz,hd,.inr ⟨G,hG,hg.center (hp.trans hw) hG (fun _ hp => hh _ (subset_closure hp))⟩⟩
end Chambers.Spoke
