import TwinHigh261
import TwinCount261

/-! Nodal pairs in the two-source high-index row are joined
to a single global section. -/

open Set
noncomputable section
namespace Chambers.Twin
open Chambers.Affine Wheel

theorem frame_nodal {f g : Coeff} {M : Matrix2} {u : Plane} (hm : Pushes M u f g)
    (hn : Nonfocal f) : Nonfocal g := by
  intro p hp
  obtain ⟨q,rfl⟩ := surj_frame hm p
  rw [(hm.eigenvalues q).1,(hm.eigenvalues q).2]
  exact hn q ((frame_zeros hm q).mp hp)

theorem Pair.without_of_row (a : Pair) {e : ℝ} (h : a.Good) (hf : a.form e ∈ U)
    (hp : profile (a.form e) = (3,0,2,0)) : a.Without e := by
  have hc := Zeros.split_count hf
  simp only [profile,Zeros.counts,Prod.mk.injEq] at hp
  have hk : (zeros (a.form e)).ncard = 2 := by omega
  have hh : ({(1,0),(-1,0)} : Set Plane) = zeros (a.form e) := by
    apply eq_of_subset_of_ncard_le _ _ (Zeros.finite (regular_of_mem hf) (simple_of_mem hf))
    · intro p h'
      rcases mem_insert_iff.mp h' with rfl|h'
      · exact a.root (by norm_num)
      rw [mem_singleton_iff.mp h']
      exact a.root (by norm_num)
    rw [hk,ncard_pair (by norm_num)]
  have hx : a.cross ≠ 0 := by
    intro he; apply regular_of_mem hf (a.μ,1) (by simp)
    unfold Pair.cross at he
    ext <;> simp [Pair.form,hom]
    linarith only [he]
  let b := e+a.B*a.ρ
  let D := b^2+4*a.cross*a.A
  change D < 0
  by_contra! hd
  let y := (Real.sqrt D - b)/(2*a.cross)
  have ht : a.cross*y^2+b*y-a.A = 0 := by
    have hw := Real.sq_sqrt hd
    unfold y
    field_simp
    dsimp only [D] at hw ⊢
    linarith only [hw]
  have hm : a.point y ∈ zeros (a.form e) := by
    change vel _ _ = 0
    rw [a.pt_motion,ht]
    rfl
  rw [←hh,mem_insert_iff,mem_singleton_iff] at hm
  have hy : y = 0 := by rcases hm with hm | hm <;> exact congrArg Prod.snd hm
  rw [hy] at ht
  linarith only [ht,a.A_pos h]

theorem pair_nodal {f : Coeff} (hf : f ∈ U) (hp : profile f = (3,0,2,0)) (hn : Nonfocal f) :
    JoinedIn U f Pair.seed.highTop := by
  obtain ⟨a,e,ha,he,hj,M,u,hm⟩ := normalize_frame hf (congrArg (fun h : Profile => h.2.2.1) hp).ge
  have hz : profile (a.form e) = (3,0,2,0) :=
    (profile_eq (mk_eq_of_joined hj.joined_subtype)).symm.trans hp
  have hh := a.without_of_row ha hj.target_mem hz
  have hk : a.Nodes e := by
    intro i hi
    have hu := frame_nodal hm hn (i,0) (a.root hi)
    have ht := a.source he hi
    rw [a.rate,a.index] at hu
    rw [a.rate] at ht
    exact ⟨ht,by linarith only [hu]⟩
  exact hj.trans ((a.to_high ⟨ha,hh,hk⟩).trans (a.high_join ha))

end Chambers.Twin
