import AscendMirror261
import AscendPositive261
import TrioFrame261

/-! Affine rotation and shearing preserve the clockwise
source sector and the saturated nest. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine Chart
open Bautin (Lane)
variable {f g : Coeff} {m : Plane}

theorem lane_cw (h : (f,m)∈Lane) : CW f m := by
  have hm : occupied f m := occupied_iff.mpr (lt_of_lt_of_le (by norm_num) h.2.2.2).ne'
  have ht := (occupied_focus hm).2
  apply CW.of_focus ht
  rw [←trace_jac,←determinant_jac] at ht
  by_contra! ha
  have hh := mul_nonneg_of_nonpos_of_nonpos h.2.2.1.le ha
  unfold Chambers.Affine.trace Affine.determinant wedge at ht
  nlinarith only [hh,ht,sq_nonneg ((jac f m).1.1-(jac f m).2.2)]

theorem lane_push {M : Matrix2} {v : Plane} (hp : Pushes M v f g) (hd : 0<Affine.determinant M)
    (h : (f,m)∈Lane) : (g,act M m+v)∈Lane := by
  have hr := hp.rotation hd (lane_cw h)
  obtain ⟨hz,hf,hj,hn⟩ := h
  refine ⟨⟨?_,?_⟩,(hp.joined hd hf).target_mem,?_,?_⟩
  · change vel g (act M m+v)=0
    rw [hp.forward,hz.1,act_zero]
  · change 0<tr g (act M m+v)*1
    rw [(hp.eigenvalues m).1]
    exact hz.2
  · simpa [wedge,act] using hr (1,0) (by simp)
  change 3≤(sizes g (act M m+v)).2
  rwa [←hp.sizes_eq]

theorem lane_fired (h : (f,m)∈Lane) : (reflect f,flipY m)∈fired :=
  ⟨⟨mirror_mark _ _ h.1.1,by rw [reflect_tr];exact h.1.2⟩,(reflect_U f).mpr h.2.1,
    by change 3≤(sizes (reflect f) (flipY m)).2;rw [←sizes_reflect];exact h.2.2.2⟩

theorem lane_high (h : (f,m)∈Lane) (ha : angularTag f=1) : leadingTag f=2 := by
  rcases leadingTag_cases f with hg|hg|hg
  · have ht := negative_delta_pos f hg
    change (if 0<delta f then 3 else 1)=(1:ℕ) at ha
    simp [ht] at ha
  · have ht : (3:ℕ∞)≤2 := h.2.2.2.trans (Node.Elliptic.ceiling h.2.1 ha hg m)
    norm_num at ht
  exact hg

theorem one_frame (h : (f,m)∈Lane) (ha : angularTag f=1) :
    ∃ g n, (g,n)∈Lane ∧ Rect g ∧ angularTag g=1 ∧ JoinedIn U f g := by
  obtain ⟨M,hm,he,hj⟩ := Affine.normalize h.2.1
  let a := change M 0 f
  have hM := change_spec M 0 f hm.ne'
  have hz : a 9=0 := he.1
  have ht : leadingTag a=2 := ((tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm).trans (lane_high h ha)
  have hc : a 10≠0 := by
    intro hn
    have hv := Binary.definite_iff.mp ht 1 0 (.inl one_ne_zero)
    simp [Binary.halfJac,hz,hn] at hv
  have hd := shear_direct hc
  have hp : Pushes (shear a) (offset a) a (process a) := change_spec _ _ _ hd.ne'
  have hl := hj.trans (hp.joined hd hj.target_mem)
  exact ⟨process a,_,lane_push hp hd (lane_push hM hm h),processed hc hz,
    (tags_eq (mk_eq_of_joined hl.joined_subtype)).1.symm.trans ha,hl⟩

end Chambers.Ascend
