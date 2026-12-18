import AscendWideObstacle261

/-! Non-degenerate stacks persist even if there is an
unrelated circuit. A regular stack at the greatest ordinate
would allow a strict increase of that ordinate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.Confinement (HasRay)
open Bautin (model)
variable {p : Params} {m : Plane} {E : ℝ}

theorem Stack.open_wide (s : Stack p m) (hp : LargerSide p) (hb : 0≤p.β) :
    ∀ᶠ v in 𝓝 (base p), 0≤(fit p v).β ∧ ∃ a, Nonempty (Stack (fit p v) a) := by
  obtain ⟨B,hB⟩ := s.full_box hp hb
  obtain ⟨a,ha,hs,hz,_⟩ := branch (p:=p) (v:=base p) hp.hp.2.2.2 s.low.pos s.low.zero
    (FourCycles.good_det s.good)
  have hi : (fit p (base p)).field.eval (a (base p))=0 := by simpa [ha] using s.low.zero
  obtain ⟨htr,hα⟩ := s.larger_source hp
  obtain ⟨L,R,hL,hl,hR,_,_,hr⟩ := window s.high htr s.mid.ray.pos s.cr.le
  have hd := eventually_nhdsWithin_sign_eq_of_deriv_pos (s.larger_slopes hp hb).2.1
    (sub_eq_zero.mpr s.mid.fix)
  obtain ⟨u,hu,hu'⟩ := ((show ∀ᶠ y in 𝓝[<] s.c,y∈Ioo L s.c from Ioo_mem_nhdsLT hl).and
    (hd.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨x,hx,hx'⟩ := ((show ∀ᶠ y in 𝓝[>] s.c,y∈Ioo s.c R from Ioo_mem_nhdsGT (s.cr.trans hR)).and
    (hd.filter_mono nhdsWithin_le_nhds)).exists
  have h₁ := sign_eq_neg_one_iff.mp (hu'.trans (sign_neg (sub_neg.mpr hu.2)))
  have h₂ := sign_eq_one_iff.mp (hx'.trans (sign_pos (sub_pos.mpr hx.1)))
  have hh : ∀ t∈Icc u R, HasRay (fit p (base p)).field (a (base p)) t := by
    rw [original,ha];exact fun t ht => hr t ⟨(hL.trans hu.1).trans_le ht.1,ht.2⟩
  have hg : Span (fit p (base p)) (a (base p)) x R := by
    rw [original,ha]
    refine ⟨hx.2,fun t ht => hr t ⟨(s.mid.ray.pos.trans hx.1).trans_le ht.1,ht.2⟩,h₂,?_⟩
    exact s.larger_outside hp hb hR (fun t ht => hr t ⟨s.high.ray.pos.trans_le ht.1,ht.2⟩)
  have hv := fixed_ray hs (hh u ⟨le_rfl,(hu.2.trans (hx.1.trans hx.2)).le⟩) hi
  have hn : FourCycles.Confinement.delta (fit p (base p)).field (a (base p)) u<0 := by
    rw [original,ha];exact h₁
  have hc : Continuous (height p) := by unfold height ceiling;fun_prop
  filter_upwards [(beta_cont p (base p) hp.pos).eventually_mem (Ioi_mem_nhds hB.beta),
    continuousAt_fst.eventually_mem (Ioi_mem_nhds (show 0<(base p).1 from hp.pos)),hz,
    hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (by rw [ha];exact s.low.pos)),
    hc.continuousAt.eventually_mem (Ioi_mem_nhds ((wide_alpha hp).mp hα)),fixed_band hs hh hi,
    hg.keep hs hi,hv.eventually_mem (Iio_mem_nhds hn)] with v hb hp' he hy ht hh hg hn
  exact ⟨hb.le,_,wide_pulse (larger_fit hp hp') he hy ht ⟨hu.2.trans hx.1,hx.2⟩ hh hn hg.inner hg.outer⟩

theorem WideLast.strict (h : WideLast p E) (hp : LargerSide p) {v : Base} (hv : v∈wideEligible p E) :
    v.1<h.u.1 := by
  obtain ⟨ha,he,hj,hb,m,⟨s⟩⟩ := hv
  have ht := s.open_wide (larger_fit hp (hp.pos.trans_le ha)) hb
  have ho := (fit_cont p).continuousAt.eventually (Duet.Hyper.near_join hj.target_mem)
  have hc : ContinuousAt (fun x : ℝ => (x,v.2)) v.1 := continuousAt_id.prodMk continuousAt_const
  have hk := hc.eventually (ho.and ht)
  obtain ⟨x,hx,hx',hh⟩ := (eventually_mem_nhdsWithin.and
    (hk.filter_mono (show 𝓝[>] v.1≤𝓝 v.1 from nhdsWithin_le_nhds))).exists
  exact lt_of_lt_of_le hx (h.greatest (x,v.2) ⟨ha.trans hx.le,he,hj.trans hx',hh⟩)

end Chambers.Ascend
