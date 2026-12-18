import AscendBranch261
import AscendSplit261
import AscendOneContact261
import AscendIsolated261
import FourCycles.Main

/-! Saturation on ordinary annuli of a strong marked source.
A contact at any of three distinct upper orbits would split to
four distinct simple orbits in the same nest. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Saddle Restoration Confinement One.Stable
open ChamberSourceVariation (affine ray)
variable {p : Params} {m : Plane} {L R x : ℝ}

theorem slice_eq {a : Plane → Plane} (h : a 0=m) :
    slice (ray p a) 0=delta p.field m := by
  funext r
  simp [Restoration.slice,ray,h]

theorem no_four (hy : 0<m.2) (he : p.field.eval m=0)
    (hh : ∀ r∈Icc L R, HasRay p.field m r) : ¬ FourSimple (delta p.field m) L R := by
  rintro ⟨x,y,z,w,hxy,hyz,hzw,h⟩
  have hn : ({x,y,z,w} : Set ℝ).encard=4 := Set.encard_eq_four.mpr
    ⟨x,y,z,w,hxy.ne,(hxy.trans hyz).ne,((hxy.trans hyz).trans hzw).ne,
      hyz.ne,(hyz.trans hzw).ne,hzw.ne,rfl⟩
  have hx := h x (by simp)
  have hit : Cross p m x := ⟨he,hy,hh _ (Ioo_subset_Icc_self hx.1),sub_eq_zero.mp hx.2.1⟩
  have hg := enclosed_good hit.surrounds he
  have h₄ : 4≤(p.field.hyperbolicNest m).encard := by
    rw [←hn]
    apply simple_rays_count hg (horiz p)
    intro r hr
    exact ⟨hh _ (Ioo_subset_Icc_self (h r hr).1),(h r hr).2⟩
  have hc := h₄.trans ((p.field.hyperbolic_count m).trans ((theorem_1_1 p.field).1 m))
  norm_num at hc

theorem bounded (hA : 0<p.A) (hq : 0<p.q) (hQ : p.q<1) (hα : p.α<0)
    (hreg : 1+4*p.k*p.C<0 ∨ (p.θ<0 ∧ 0≤p.β)) (hm : m∈p.field.good) (hy : 0<m.2)
    (hh : ∀ r∈Icc L R, HasRay p.field m r)
    (hl : 0<delta p.field m L) (hu : delta p.field m R≠0)
    (hc : ∀ x, Triple (delta p.field m) L R x → iteratedDeriv 3 (delta p.field m) x<0) :
    ¬FourCountingMultiplicity (delta p.field m) L R := by
  intro hf
  obtain ⟨a,ha,hs,he⟩ := lane_branch (p.saddleRange_of_positive hA hq hQ) hy hm
  let D := ray p a
  have hb : slice D 0=delta p.field m := slice_eq ha
  have hr (r : ℝ) (ht : r∈Icc L R) : AnalyticAt ℝ D (r,0) ∧
      ∀ᶠ u in 𝓝 (r,(0:Plane)), HasRay (affine p u.2).field (a u.2) u.1 :=
    regular_ray (lane_smooth p).contDiffAt.analyticAt hs
      (by simpa [ha] using hh _ ht) (by simpa [ha] using hm.1)
  have hret : ∀ᶠ t in 𝓝 (0:Plane), ∀ r∈Icc L R, HasRay (affine p t).field (a t) r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r ht
    have hc : ContinuousAt (fun q : Plane × ℝ => (q.2,q.1)) (0,r) := continuousAt_snd.prodMk continuousAt_fst
    exact hc.eventually (hr r ht).2
  have hpos : 0<(a 0).2 := by rwa [ha]
  have he' : p.field.eval (a 0)=0 := by rw [ha];exact hm.1
  have hray (x : ℝ) (h : Neutral (slice D 0) L R x) : HasRay p.field (a 0) x := by
    rw [ha]
    exact hh _ (Ioo_subset_Icc_self h.1.1)
  have ht (x : ℝ) (h : Neutral (slice D 0) L R x) :=
    ChamberSourceVariation.ray_derivatives hA hq hQ hα hreg hs hpos he' (hray x h) h.1.2 h.2
  rw [←hb] at hl hu hf hc
  have hf' := split_source (fun r hx => (hr r hx).1.contDiffAt) hl hu hf (fun r h => (ht r h).1)
    (fun x y h k hxy => ChamberSourceVariation.ray_order hA hq hQ hα hreg hs hpos he'
      (hray x h) (hray y k) h.1.2 h.2 k.1.2 k.2 hxy)
    (fun r h => (ht r h.1).2 h.2) hc
  have hnear := hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds hpos)
  obtain ⟨u,hu,hy',he'',hh'⟩ := (hf'.and_eventually (hnear.and (he.and hret))).exists
  exact no_four hy' he'' hh' hu

theorem cubic (hp : p.saddleRange) (hq : 0<p.q) (hQ : p.q<1) (hα : p.α<0)
    (hdisc : 1+4*p.k*p.C<0) (hm : m∈p.field.good) (hy : 0<m.2)
    (hh : HasRay p.field m x) (h : Triple (delta p.field m) L R x) :
    iteratedDeriv 3 (delta p.field m) x<0 := by
  obtain ⟨G,hg,hr⟩ := hh.orbit hm.1 (sub_eq_zero.mp h.1.1.2)
  have he : launch m x∈G∩markRay m := hg.symm ▸ mem_singleton _
  have hv := periodic_inside hr.periodic hm (horiz p) he.1
  have hu := upper_orbit hr.periodic hv hm.1 hy
  have h₁ := (contact_iff_displacement (hh.regular hm.1).1.contDiffAt).mpr ⟨h.1.1.2,h.1.2,h.2⟩
  exact ChamberInputs.single_source hp hq hQ hdisc hα hu hr h₁

theorem annulus (hp : p.saddleRange) (hq : 0<p.q) (hQ : p.q<1) (hα : p.α<0)
    (hdisc : 1+4*p.k*p.C<0) (hm : m∈p.field.good) (hy : 0<m.2)
    (hh : ∀ r∈Icc L R, HasRay p.field m r) (hl : 0<delta p.field m L) (hu : delta p.field m R≠0) :
    ¬FourCountingMultiplicity (delta p.field m) L R :=
  bounded hp.1 hq hQ hα (.inl hdisc) hm hy hh hl hu
    (fun _ h => cubic hp hq hQ hα hdisc hm hy (hh _ (Ioo_subset_Icc_self h.1.1.1)) h)

end Chambers.Ascend
