import SkiesJetShift261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
open Chambers.Affine Sct Sct.Cut Sct.Hold
variable (P:Table) {x:Plane} {e:ℝ}
def left (e t:ℝ):=P.damp t*P.link t-P.taper t*(P.h₁ t-e*(t-1))
theorem left_end (ht:P.h<P.A):0<P.left 0 P.B:=by
  unfold left;rw [←P.follow ht]
  linarith only [mul_neg_of_neg_of_pos P.tap_neg (P.wedge_at ht)]
theorem eq_left (ht:P.h<P.A) (hx:0<x.1):
    P.margin x.1+e*P.help x=(P.B-x.1)*P.left e x.1+e*(x.1+P.p*(x.1-1))*x.2^2:=by
  unfold margin help left;rw [←P.residual ht hx,P.tap,P.factor ht];ring
theorem push_left (ht:P.h<P.A) (hx:x.1∈Ioc 0 P.B) (hn:x≠(1,0)):
    ∀ᶠ z:ℝ×Plane in 𝓝 (0,x),0<z.1→z.2.1∈Ioo 0 P.B→0<P.margin z.2.1+z.1*P.help z.2:=by
  have h₀:ContinuousAt (fun z:ℝ×Plane=>z.2.1) (0,x):=continuousAt_snd.fst
  have h₁:ContinuousAt (fun z:ℝ×Plane=>P.left z.1 z.2.1) (0,x):=by
    have hh (f:ℝ→ℝ) (h:AnalyticAt ℝ f x.1):ContinuousAt (fun z:ℝ×Plane=>f z.2.1) (0,x):=
      h.continuousAt.comp (f:=fun z:ℝ×Plane=>z.2.1) (x:=(0,x)) h₀
    exact ((hh _ (P.damp_an hx.1)).mul (hh _ (P.link_an ht hx.1))).sub
      ((hh _ (P.tap_an hx.1)).mul ((hh _ (P.h₁_an hx.1)).sub (continuousAt_fst.mul (h₀.sub continuousAt_const))))
  rcases hx.2.eq_or_lt with hb|hb
  · have hh:0<P.left 0 x.1:=by rw [hb];exact P.left_end ht
    filter_upwards [h₁.eventually_const_lt hh,h₀.eventually_const_lt (hb.symm ▸ P.gt)] with z hz hy he hu
    rw [P.eq_left ht hu.1]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu.2) hz)
      (mul_nonneg (mul_nonneg he.le (add_pos hu.1 (mul_pos P.power (sub_pos.mpr hy))).le) (sq_nonneg _))
  rcases eq_or_ne x.1 1 with he|he
  · have hs:0<P.help x:=by
      have hu:x.2≠0:=fun hu=>hn (Prod.ext he hu)
      simpa [help,he] using sq_pos_of_ne_zero hu
    have hj:ContinuousAt (fun z:ℝ×Plane=>P.help z.2) (0,x):=by
      have hj:=hx.1
      unfold help fire pi G;fun_prop (disch:=positivity)
    filter_upwards [hj.eventually_const_lt hs] with z hz ha hq
    apply add_pos_of_nonneg_of_pos _ (mul_pos ha hz)
    rcases eq_or_ne z.2.1 1 with hh|hh
    · rw [hh,margin,sub_self];simp
    exact (P.margin_pos hq hh).le
  have hm:ContinuousAt (fun z:ℝ×Plane=>(P.B-z.2.1)*P.left z.1 z.2.1+
    z.1*(z.2.1+P.p*(z.2.1-1))*z.2.2^2) (0,x):=by fun_prop
  have hv:0<(P.B-x.1)*P.left 0 x.1+0*(x.1+P.p*(x.1-1))*x.2^2:=by
    rw [←P.eq_left ht hx.1,zero_mul,add_zero];exact P.margin_pos ⟨hx.1,hb⟩ he
  filter_upwards [hm.eventually_const_lt hv] with z hz _ hq
  rwa [P.eq_left ht hq.1]
theorem place_c (hx:0<(P.place x).1):ContinuousAt P.place x :=
  (site_c hx).continuousAt.comp (show ContinuousAt (act P.map) x from by unfold act;fun_prop)
theorem center_ne (hn:x≠0):P.place x≠(1,0):=fun e=>hn (P.inject_place (e.trans P.first_mark.symm))
variable {P} {E:Base} {N:Matrix2} {u:ℝ}
theorem Rate.capture (r:P.Rate E N u) (h:P.Wobbles) (hv:Hold.Jet.LocalAir P.sec):
    ∀ᶠ w:Base×Base×ℝ in 𝓝 (P.sec,E,0),0<w.2.2 → Sectorial w.1 → (∃K,Wheel.Guard w.1.W K) →
      Hold.crossing (w.1+w.2.2 • w.2.1) :=by
  have hc:IsCompact (P.place '' sky P.sec):=
    (Hold.Jet.compact_sky hv.toGap).image_of_continuousOn (fun x hx=>(P.place_c (P.land (sky_angle hx)).1).continuousWithinAt)
  have hi:∀ᶠ t in 𝓝 (0:ℝ),∀z∈P.place '' sky P.sec,0<t→z.1∈Ioo 0 P.B→0<P.margin z.1+t*P.help z:=by
    apply hc.eventually_forall_of_forall_eventually
    rintro z ⟨x,hx,rfl⟩;exact P.push_left h.2 (P.land (sky_angle hx)) (P.center_ne (hv.ne hx))
  have he:∀ᶠ t in 𝓝 (0:ℝ),0<P.h₁ P.B-t*P.b-P.damp P.B*P.db:=by
    have hl:ContinuousAt (fun t:ℝ=>P.h₁ P.B-t*P.b-P.damp P.B*P.db) 0:=by fun_prop
    exact hl.eventually_const_lt (by simpa using P.wedge_at h.2)
  have hj:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  obtain ⟨t,ht,hm,hn⟩:=(hj.and ((hi.and he).filter_mono nhdsWithin_le_nhds)).exists
  have hs:=r.vertical h.2 hn
  have hu:ContDiffAt ℝ 1 (P.offset N t) (1,0):=by
    apply P.offset_c _ h.2
    · rw [P.peg];exact P.big
    rw [P.peg];simpa [den] using P.tap_neg.ne
  apply hv.capture hs hu
  intro p hp;rcases eq_or_ne p (1,0) with rfl|hp'
  · exact ⟨hu,by rw [peg_reaction];exact hs.corner hv.pos⟩
  have hx:=P.location (sky_angle hp) hp'
  have hd:=(P.den_pos ⟨hx.1,hx.2.le⟩ (P.center_ne (hv.ne hp))).ne'
  refine ⟨P.offset_c _ h.2 hx.1 hd,.inl ?_⟩
  apply pos_of_mul_pos_right _ (mul_pos (sq_pos_of_pos P.wp) P.mp).le
  rw [r.score h hx.1 hd]
  exact div_pos (hm _ ⟨_,hp,rfl⟩ ht hx) (sq_pos_of_pos hx.1)
end Chambers.Skies.Median.Jet.Table