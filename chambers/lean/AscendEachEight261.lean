import AscendEachEnd261
import SkiesBoth261
import ExactThreeBounds261

/-! Coverage of the three-direction fields with two occupied nests. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open Chambers.Affine
open Bautin (model)
open Bautin.Sky (Pure)
open FourCycles (Params)
variable {x : Dual.Fields (-1)}

theorem clean_field (hd : leadingTag x=2) (hc : (Zeros.saddles x).ncard=0)
    (hx : sizes x 0=(2,1)) : ∃y : U,Balanced y ∧ JoinedIn U x.val (reflect y.val) := by
  have hm : Low (2,1) x.val 0 := ⟨⟨(occupied_focus x.2.2.2.2.2.1).1,
    by rw [x.2.2.2.1.2];norm_num,x.2.1,hx⟩,x.2.2.2.2.1⟩
  obtain ⟨p,m,hp,ha|ha⟩ := Duets.frame (x:=display (false,false) x) hm
    (by norm_num) (by norm_num) hd (source_three x.2.2.1)
  swap
  · exact ((warm hp).not_gt ha.1).elim
  have he := same_pure ((pure_iff x.2.1).mpr hc) ha.2
  have hv : Pure (model p) := by
    intro u hu
    rw [←reflect_det]
    exact he _ (mirror_mark _ _ hu)
  refine ⟨⟨model p,hp.live⟩,?_,ha.2⟩
  apply Interior.balanced (p:=p)
  exact ⟨⟨hp.toLargerSide,hv,hp.live,m,(evalu _ _).symm.trans hp.zero,hp.size⟩,JoinedIn.refl hp.live⟩

theorem reached (hd : leadingTag x=2) (hc : (Zeros.saddles x).ncard=0)
    (hx : sizes x 0=(2,1)) : ConnectedComponents.mk x∈Dual.Tied.subset (-1) := by
  obtain ⟨y,hy,he,_⟩ := Dual.Tied.concrete (s:= -1) (some (.low,true)) (by norm_num [Dual.sign,Dual.Tied.picture])
  have hh : Chambers.profile y=(3,0,1,1) := congrArg Prod.fst he
  have hz : (Zeros.saddles y).ncard=0 := congrArg (fun z=>z.2.1) hh
  have ht : leadingTag y=2 := by
    have hi := Zeros.profile_index y.2.1
    have h₁ : (Zeros.sources y).ncard=1 := congrArg (fun z=>z.2.2.1) hh
    have h₂ : (Zeros.sinks y).ncard=1 := congrArg (fun z=>z.2.2.2) hh
    omega
  obtain ⟨u,hu,h₁⟩ := clean_field ht hz (congrArg Prod.snd he)
  obtain ⟨v,hv,h₂⟩ := clean_field hd hc hx
  exact ⟨y,Dual.Tied.covers.mpr ⟨_,hy⟩,Binest.same_component ((h₁.trans (reflected_path _ (hu.equal hv))).trans h₂.symm)⟩

end Chambers.Ascend.Duets.OneEach

namespace Chambers.Dual
open Chambers.Affine

theorem minus_single : bins (-1) unequalCounts (2,1)=4 := by
  have he : layer (-1) unequalCounts (2,1)=Tied.subset (-1) := by
    ext c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    constructor
    · rintro ⟨y,he,hy⟩
      rw [←he]
      rcases Tied.degree y with h|h
      · exact Tied.zero_degree h
      by_cases ht : (Zeros.saddles y).ncard=0
      · exact Ascend.Duets.OneEach.reached h ht hy
      exact Skies.Pop.reached ⟨Ascend.source_three y.2.2.1,h,ht⟩
    exact fun h=>⟨x,rfl,tied_pair h⟩
  rw [bins,he,Tied.four]

theorem exact_eight : countTwo (-1)=8 :=
  (two_nests_minus_sufficient minus_single.le Ascend.Duets.three_dual_upper.1
    Ascend.Duets.three_dual_upper.2).antisymm eight_minus
end Chambers.Dual
