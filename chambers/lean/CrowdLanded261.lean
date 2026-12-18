import CrowdExit261

/-! An outward turn from a lone occupied mark reaches a
regular alignment before losing the source. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F M reachTime detM_pos)
variable {f : Coeff} {a b t : ℝ} {s : Plane}
theorem signsX {p : Offset.Raw} {m s : Plane} (hg : 0<p.g)
    (hm : vel p.make m=0) (hy : 0<m.2) (hs : vel p.make s=0) (hu : s.2<0) : m.1<0 ∧ 0<s.1 :=
  ⟨neg_of_mul_neg_left (((rectangular _).xy hm).trans_lt (neg_neg_of_pos hg)) hy.le,
   pos_of_mul_neg_left (((rectangular _).xy hs).trans_lt (neg_neg_of_pos hg)) hu.le⟩

theorem Venture.front (h : Venture a b f s) (ht : t<0) (he : ¬Offshore a (F a b f t) s)
    (hu : ∀u∈Ioc t 0,Offshore a (F a b f u) s) :
    ∃x u y,Ground (seen a (F a b f t)) x u y := by
  let v := fun u=>F a b f u
  let p := fun u=>seen a (v u)
  let m := fun u=>imageAt a (v u) 0
  let z := fun u=>imageAt a (v u) s
  have hm (u) : vel (p u).make (m u)=0 :=
    ((h.base u).push.forward 0).trans (by rw [(h.fixed u 0).mpr h.rotor.base,act_zero])
  have hz (u) : vel (p u).make (z u)=0 :=
    ((h.base u).push.forward s).trans (by rw [(h.fixed u s).mpr h.station,act_zero])
  have hr : ∀ᶠ u in 𝓝[>] t, (z u).2<0 ∧ 0<(m u).2 ∧ 0<(p u).g ∧ (m u).1<0 ∧ 0<(z u).1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds ht)] with u ht hu'
    obtain ⟨h₁,h₂,h₃⟩ := hu u ⟨ht,hu'.le⟩
    exact ⟨h₁,h₂,h₃,signsX h₃ (hm u) h₂ (hz u) h₁⟩
  have bound {b : ℝ→ℝ} (hb : Continuous b) (he : ∀ᶠ u in 𝓝[>] t, 0<b u) : 0≤b t :=
    ge_of_tendsto ((hb.tendsto _).mono_left nhdsWithin_le_nhds) (he.mono (fun _ h=>h.le))
  have below {b : ℝ→ℝ} (hb : Continuous b) (he : ∀ᶠ u in 𝓝[>] t, b u<0) : b t≤0 :=
    le_of_tendsto ((hb.tendsto _).mono_left nhdsWithin_le_nhds) (he.mono (fun _ h=>h.le))
  have hk := h.base t
  have hd := (h.det_now t s).trans_lt (mul_neg_of_pos_of_neg (detM_pos h.pos t) h.saddle)
  obtain ⟨u,hu⟩ := edge_ground hk.model (bound (h.entry 6) (hr.mono (fun _ h=>h.2.2.1)))
    (hm _) (bound (h.position 0).snd (hr.mono (fun _ h=>h.2.1))) (below (h.position 0).fst (hr.mono (fun _ h=>h.2.2.2.1)))
    ((h.lower (ht.trans h.duration)).trans_eq (hk.push.eigenvalues _).1.symm)
    ((h.determinant_pos _).trans_eq (hk.push.eigenvalues _).2.symm)
    (hz _) (below (h.position s).snd (hr.mono (fun _ h=>h.1)))
    (bound (h.position s).fst (hr.mono (fun _ h=>h.2.2.2.2))) ((hk.push.eigenvalues _).2.trans_lt hd) he
  exact ⟨_,u,_,hu⟩

def Landed (f : Coeff) := ∃p x u y,Ground p x u y ∧ JoinedIn U f p.make

theorem Landed.prepend {g : Coeff} (h : Landed g) (k : JoinedIn U f g) : Landed f := by
  obtain ⟨p,x,u,y,h,hj⟩ := h
  exact ⟨p,x,u,y,h,k.trans hj⟩

theorem Expedition.lands (h : Expedition a b f s) (he : equalCounts (sizes f 0))
    (ho : Offshore a f s) : Landed f := by
  let k := h.toVenture
  obtain ⟨t,ht,hv,hu⟩ := k.exit ho
  obtain ⟨x,u,y,hg⟩ := k.front ht hv hu
  have hk := k.base t
  have hr := hk.push.regular.mp hg.regular
  have hj : JoinedIn U f (F a b f t) := by
    nth_rw 1 [←Node.Elliptic.start a b f]
    have hp := ((convex_Icc (𝕜:=ℝ) t 0).isPathConnected (nonempty_Icc.mpr ht.le)).image (Node.Elliptic.continuousF a b f)
    apply (hp.joinedIn _ (mem_image_of_mem _ (right_mem_Icc.mpr ht.le)) _ (mem_image_of_mem _ (left_mem_Icc.mpr ht.le))).mono
    rintro _ ⟨z,hz,rfl⟩
    rcases hz.1.eq_or_lt with hh|hh
    · rwa [←hh]
    exact h.out_regular he hz.2 (fun r hr=>hu r ⟨hh.trans_le hr.1,hr.2⟩)
  exact ⟨_,_,_,_,hg,hj.trans (hk.push.joined hk.direct hr)⟩
end Chambers.Fence.Crowd
