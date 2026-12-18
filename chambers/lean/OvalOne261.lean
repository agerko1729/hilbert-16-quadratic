import OvalEntry261
import OvalConnect261

/-! One direction, two equilibria and one periodic image.
    A clockwise source fixes the spatial and temporal normalization. -/
open Set
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Offset (Raw)
open Fact
variable {p : Raw} {f : Coeff} {m n : Plane}

theorem Ends.vacant (h : Ends p m n) (hr : p.make∈U) (hs : sizes p.make m=(1,1)) :
    ¬Carries p n ∧ 0<tr p.make n := by
  have hn : sizes p.make n=(1,0) := by
    simpa using h.companion (a:=1) (b:=0) (by simpa using hs)
  have he : ¬Carries p n := by rw [carries_occ hr h.bot,occupied_iff,hn];simp
  have ht := trace_ne_zero hr n h.bot h.dn
  exact ⟨he,(lt_or_gt_of_ne ht).resolve_left (fun hv => he (h.forced_bottom hv))⟩

theorem Pop.only_one (h : Pop f) (he : vel f m=0) (ht : 0<tr f m) (hc : CW f m)
    (hs : sizes f m=(1,1)) {v : Shape} (hv : v.Strip 0) (hp : v.F 0∈U) :
    JoinedIn U f (reflect (v.F 0)) := by
  obtain ⟨p,r,s,hp',hr,hj,ht,hm⟩ := h.once he ht hc (by rw [hs])
  rw [hs] at hm
  obtain ⟨u,b,a,hb,hfit,ha,_,hk,hr',_,htr,_⟩ := standardize hp' hr
  have he := hb.ends hfit
  obtain ⟨hn,hq⟩ := he.vacant hk.target_mem (hr'.symm.trans hm)
  have h' := Shape.strip_of hb hfit (htr.symm ▸ mul_pos ha ht) hq
  have hj' := hk.trans (h'.to_middle hk.target_mem hn hv hp)
  exact hj.trans (orient_joined (false,true) hj')

theorem Pop.of_profile {s t : ℕ} (hf : f∈U) (hs : profile f=(1,0,s,t)) (hn : s+t=2) : Pop f := by
  have ha : angularTag f=1 := congrArg Prod.fst hs
  have hq : (Zeros.saddles f).ncard=0 := congrArg (fun z => z.2.1) hs
  have hx : (Zeros.sources f).ncard=s := congrArg (fun z => z.2.2.1) hs
  have hy : (Zeros.sinks f).ncard=t := congrArg (fun z => z.2.2.2) hs
  have hv := (Zeros.profile_index hf).2
  rw [hq,hx,hy] at hv
  exact ⟨hf,by omega,ha,hq⟩

theorem row_only {x y : sourceFields 1 equalCounts} (hx : Pop x) (hy : Pop y)
    (h₁ : sizes x 0=(1,1)) (h₂ : sizes y 0=(1,1)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨v,hv,hp⟩ := Shape.middle
  have hj (x : sourceFields 1 equalCounts) (h : Pop x) (he : sizes x 0=(1,1)) :
      JoinedIn U x.val (reflect (v.F 0)) :=
    h.only_one x.2.2.2.1.1 (by rw [x.2.2.2.1.2];exact zero_lt_one) x.2.2.2.2.1 he hv hp
  exact SecWeak.row_component ((hj x hx h₁).trans (hj y hy h₂).symm)

end Chambers.Fence
