import HoldLing261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
theorem Ling.stretched {a b:Pair} (h:a.Ling) (hg:b.RailData) {c d:ℝ}
    (hc:0<c) (hd:0<d) (hb:b=a.stretch c d) : b.Ling := by
  obtain ⟨e,he,h⟩:=h
  have hu:b.swing=a.swing.stretch c d:=by rw [hb];simp [stretch,swing,neg_div]
  have hv:Pushes (diag d) 0 (c • a.swing.form e) (b.swing.form (c*e)):= by
    rw [hu];exact stretch_frame hd.ne' _ _ _
  have hs(i:ℝ):sizes (a.swing.form e) (i,0)=sizes (b.swing.form (c*e)) (i,0) := by
    simpa [diag,act] using (sizes_scale hc.ne' _ _).trans (hv.sizes_eq (i,0))
  have ht:|b.β|<c*e:=by rw [hb];simpa [stretch,abs_mul,abs_of_pos hc] using mul_lt_mul_of_pos_left he hc
  have hk:|b.swing.β|<c*e:=by simpa [swing] using ht
  exact ⟨c*e,ht,hg.swing,h.sign,hv.regular.mpr ((scale_U hc.ne' _).mpr h.regular),b.swing.source hk h.sign,
    by rw [occupied_iff,←hs,←occupied_iff];exact h.cycle,by rw [←hs];exact h.alone,
    by rw [occupied_iff,←hs,←occupied_iff];exact h.vacant⟩
end Chambers.Twin.Pair
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {v k A m r u:ℝ}
theorem Sector.split_of_ling (h:Sector A m r u) (hv:0<v) (hk:0<k)
    (hl:(model v k A m r u).Ling) : 2*m*r<A-1 := by
  by_contra! hn
  let B:=fun t:ℝ=>model v k t m r u
  have ha:A≠0:=(zero_lt_one.trans h.width).ne'
  have he:∀ᶠ t in 𝓝 A,(B t).RailData → (B t).Ling:= by
    apply hl.follows
    intro e
    change ContinuousAt (fun t=>(B t).swing.form e) A
    apply continuousAt_pi.mpr
    intro i;fin_cases i <;>simp [B,model,P,Pair.swing,Pair.form] <;>fun_prop (disch:=assumption)
  have hq:∀ᶠ t in 𝓝 A,Sector t m r u:= by
    have hc:Continuous (fun t=>sign t m r u):=by unfold sign L;fun_prop
    filter_upwards [eventually_gt_nhds h.width,eventually_lt_nhds h.scale,hc.continuousAt.eventually_lt_const h.first] with t ht hy hk
    exact ⟨ht,hy,h.roots,h.other,h.skew,hk⟩
  obtain ⟨t,ht,he,hq⟩:=((eventually_mem_nhdsWithin (s:=Iio A)).and ((he.and hq).filter_mono nhdsWithin_le_nhds)).exists
  have hp:=hq.aligned hv hk (show t-1<2*m*r by change t<A at ht;linarith only [hn,ht])
  exact (he hp.1).not_pure hp
end Chambers.Twin.Branch.Mixed