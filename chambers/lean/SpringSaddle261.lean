import SpringImpact261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
namespace Fleet
variable (w:Fleet f p m) {K:Set Space}
def Hit (z:Plane):=∀U∈𝓝 z,∃ᶠi in (tail:Filter ℕ),∃a∈w.g i,a∈U
def Blocks (V:Set Plane):=∃K:Set Space,IsClosed K ∧ (∀ᶠi in (tail:Filter ℕ),Lift.up '' w.g i⊆K) ∧
    ∀a∈K,0<a.2→affine a∉V
theorem avoids {z:Plane} (h:¬w.Hit z):w.Blocks {z}:=by
  unfold Hit at h
  push Not at h
  obtain ⟨U,hU,hn⟩:=h
  refine ⟨closure (Lift.up '' Uᶜ),isClosed_closure,?_,?_⟩
  · filter_upwards [hn] with i hi
    rintro _ ⟨u,hu,rfl⟩
    exact subset_closure ⟨u,hi u hu,rfl⟩
  intro a ha hw hh
  rw [mem_singleton_iff] at hh
  have hj:∀ᶠ v in 𝓝 a,affine v∈U:=(Ridge.affine_cont hw).eventually (hh.symm ▸ hU)
  obtain ⟨v,⟨u,hu,rfl⟩,hv⟩:=((mem_closure_iff_frequently.mp ha).and_eventually hj).exists
  exact hu (Lift.affine_up u ▸ hv)
theorem separate {S:Set Plane} (hs:S.Finite) (h:∀z∈S,¬w.Hit z):w.Blocks S:=by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨univ,isClosed_univ,.of_forall fun i=>subset_univ _,by simp⟩
  | @insert z S hz hs ih =>
    obtain ⟨J,hj,hf,hx⟩:=ih (fun v hv=>h v (mem_insert_of_mem _ hv))
    obtain ⟨K,hk,hg,hy⟩:=w.avoids (h z (mem_insert ..))
    refine ⟨J∩K,hj.inter hk,(hf.and hg).mono (fun _ h=>subset_inter h.1 h.2),?_⟩
    rintro a ⟨ha,hb⟩ hw (he|he)
    · exact hy _ hb hw he
    exact hx _ ha hw he
def Danger (p:Raw):Set Plane:={z|vel p.make z=0 ∧ det p.make z<0 ∧ 0≤tr p.make z}
theorem danger (h:Corners.Room p.make m) (hw:¬w.Guarded):∃z∈Danger p,w.Hit z:=by
  by_contra! hn
  have hs:(Danger p).Finite:=(Zeros.finite (leading_of_good_infinity h.inf) h.simple).subset (fun _ he=>he.1)
  obtain ⟨K,hK,hg,hb⟩:=w.separate hs hn
  apply hw
  refine ⟨K,hK,⟨by rw [Sct.Inlet.neg_tag,h.low];norm_num,?_⟩,hg⟩
  intro z hm hz hv
  have he:=finite_zero hv.ne' hz.2.1
  have hd:=(hz.2.2.resolve_right (fun hh=>hv.ne' hh.1)).2
  have hu:radial (-p.make) z=0:=by
    have hx:=congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hv.ne')
  rw [Return.divS_affine _ hv.ne',hu,mul_zero,sub_zero,Node.neg_tr]
  rw [Node.neg_vel,neg_eq_zero] at he
  rw [Node.neg_det] at hd
  exact mul_pos hv (neg_pos.mpr (lt_of_not_ge fun ht=>hb z hm hv ⟨he.2,hd,ht⟩))
end Fleet
end Chambers.Rock.Spring