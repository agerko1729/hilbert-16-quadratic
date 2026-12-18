import OvalAlign261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m n : Plane}

def rootPoly (p : Raw) (y : ℝ) :=
  p.q*p.g^2 - p.d*p.g*y + (p.j-p.B*p.g)*y^2 + p.e*y^3 + p.C*y^4
def recipPoly (p : Raw) (y : ℝ) :=
  p.q*p.g^2*y^4 - p.d*p.g*y^3 + (p.j-p.B*p.g)*y^2 + p.e*y + p.C

theorem Oval.some_top (h : Oval p) : ∃ m, 0<m.2 ∧ vel p.make m=0 := by
  have hc : Continuous (recipPoly p) := by unfold recipPoly;fun_prop
  have hg : recipPoly p 0<0 := by simpa [recipPoly] using h.cp
  obtain ⟨x,hx,hd⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0<x from self_mem_nhdsWithin).and
    ((hc.continuousAt.eventually_lt continuousAt_const hg).filter_mono nhdsWithin_le_nhds)).exists
  have he : rootPoly p (1/x)=recipPoly p x / x^4 := by unfold rootPoly recipPoly;field_simp
  have ht : rootPoly p (1/x)<0 := he.symm ▸ div_neg_of_neg_of_pos hd (pow_pos hx 4)
  have hh : 0<rootPoly p 0 := by simpa [rootPoly] using mul_pos h.lo (sq_pos_of_pos h.offset)
  have hb : Continuous (rootPoly p) := by unfold rootPoly;fun_prop
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' (one_div_pos.mpr hx).le hb.continuousOn ⟨ht.le,hh.le⟩
  have hy : 0<y := hy.1.lt_of_ne (fun e => hh.ne' (e.symm ▸ he))
  refine ⟨(-p.g/y,y),hy,?_⟩
  have hP : (vel p.make (-p.g/y,y)).1 = rootPoly p y/y^2 := by
    simp [vel,hom,Raw.make,rootPoly];field_simp;ring
  apply Prod.ext
  · simp [hP,he]
  simp [vel,hom,Raw.make,hy.ne']
theorem Oval.some_bot (h : Oval p) : ∃ n, n.2<0 ∧ vel p.make n=0 := by
  obtain ⟨m,hm,he⟩ := h.opp.some_top
  exact ⟨-m,neg_neg_of_pos hm,by rw [←opp_vel,neg_neg];exact he⟩

structure Pop (f : Coeff) : Prop where
  regular : f∈U
  degree : leadingTag f=2
  dir : angularTag f=1
  none : (Zeros.saddles f).ncard=0

variable {f g : Coeff}
theorem Pop.through (h : Pop f) (hj : JoinedIn U f g) : Pop g := by
  have he := mk_eq_of_joined hj.joined_subtype
  have ht := tags_eq he
  have hh : (Zeros.saddles f).ncard=(Zeros.saddles g).ncard :=
    congrArg (fun p => p.2.1) (profile_eq he)
  exact ⟨hj.target_mem,ht.2.symm.trans h.degree,ht.1.symm.trans h.dir,hh.symm.trans h.none⟩

theorem Pop.fin (h : Pop f) : (zeros f).Finite :=
  Zeros.finite (regular_of_mem h.regular) (simple_of_mem h.regular)
theorem Pop.pos (h : Pop f) (z : Plane) (he : vel f z=0) : 0<det f z := by
  rcases lt_or_gt_of_ne (simple_of_mem h.regular z he) with hn|hn
  · have hs : (Zeros.saddles f).Finite := h.fin.subset (fun _ hx => hx.1)
    have hv := (Set.ncard_pos hs).mpr ⟨z,he,hn⟩
    rw [h.none] at hv
    exact hv.false.elim
  exact hn
theorem Pop.total (h : Pop f) : (zeros f).ncard=2 := by
  have he : zeros f=Chart.marks f := by
    ext z;exact ⟨fun he => ⟨he,h.pos _ he⟩,And.left⟩
  have hv := (Zeros.profile_index h.regular).2
  rw [h.degree,h.none] at hv
  rw [he,Chart.mark_count h.regular]
  omega
theorem Pop.ends (h : Pop p.make) (hg : 0<p.g) : ∃ m n, Ends p m n := by
  have ho := profile_oval h.regular h.degree h.dir hg
  obtain ⟨m,hm,he⟩ := ho.some_top
  obtain ⟨n,hn,hz⟩ := ho.some_bot
  have hne : m≠n := by rintro rfl;exact hn.not_gt hm
  have hh : ({m,n}:Set Plane)=zeros p.make := by
    apply Set.eq_of_subset_of_ncard_le _ _ h.fin
    · rintro _ (rfl|rfl) <;> assumption
    rw [h.total,Set.ncard_pair hne]
  exact ⟨m,n,ho,hm,hn,he,hz,h.pos m he,h.pos n hz,fun z hz => show z∈({m,n}:Set Plane) from hh.symm ▸ (show z ∈ zeros p.make from hz)⟩

end Chambers.Fence
