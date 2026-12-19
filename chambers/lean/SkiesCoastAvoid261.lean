import SkiesCoastLip261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine
open FourCycles Confinement Restoration One.Stable
variable {f:Coeff} {x y:ℝ} {m:Chambers.Plane}
def Lone (f:Coeff) (m:Chambers.Plane):=tr f m<0 ∧ ¬neutral f ∧ ((field f).nest m).encard=1
theorem simple_hit (h:¬neutral f) (hz:(field f).eval m=0) (hx:x∈Ascend.hits (field f) m):
    deriv (Confinement.delta (field f) m) x≠0:=by
  intro he
  rw [delta_eq hx.1 hz,sub_eq_zero] at he
  obtain ⟨G,_,hr⟩:=hx.1.orbit hz (sub_eq_zero.mp hx.2)
  exact h ((Return.neutral_iff_return _).mpr ⟨G,_,_,hr,he⟩)
theorem Lone.crosses (h:Lone f m) (hh:(field f).T (1,0)=0):
    ∃G∈(field f).nest m,∃x∈Ascend.hits (field f) m,launch m x∈G ∧
      ∀r∈Ascend.hits (field f) m,0<deriv (Confinement.delta (field f) m) r:=by
  have hr:(field f).trace m<0:=(field_trace _ _).trans_lt h.1
  obtain ⟨G,hG⟩:=encard_ne_zero.mp (h.2.2.trans_ne one_ne_zero)
  have hg:m∈(field f).good:=(disk_marks _).subset_good ⟨G,hG⟩
  obtain ⟨u,_,hu,hm⟩:=launches hG.1.1 hG.2.2
  let x:=u true
  have hd:=disk_return hG.1.1 hG.2.2 hg.1 hh hu (hm true)
  have hf:x∈Ascend.hits (field f) m:=⟨hd x ⟨hu,le_rfl⟩,sub_eq_zero.mpr (periodic_fixed hG.1.1 hG.2.2 hg.1 hh hu (hm true))⟩
  have he:=encard_le_one_iff_subsingleton.mp ((Ascend.hit_count hg hh hr.ne).trans_eq h.2.2)
  obtain ⟨b,hb,hv⟩:=((show ∀ᶠ b in 𝓝[>] (0:ℝ),b∈Ioo 0 x from Ioo_mem_nhdsGT hu).and
    ((sink_sign ⟨hg,hr⟩).filter_mono nhdsWithin_le_nhds)).exists
  have hi (r:ℝ) (hr:r∈Icc b x):=hd r ⟨hb.1.trans_le hr.1,hr.2⟩
  obtain ⟨r,hr,ha,hj⟩:=find_cross true (f:=Confinement.delta (field f) m) hb.2
    (fun r hr=>((hi r hr).regular hg.1).1.sub analyticAt_id) ⟨(hv (hd _ ⟨hb.1,hb.2.le⟩)).le,hf.2.ge⟩
  have ho:r∈Ascend.hits (field f) m:=⟨hi r hr,ha⟩
  exact ⟨G,hG,x,hf,hm true,fun s hs=>(he ho hs) ▸ lt_of_le_of_ne hj (simple_hit h.2.1 hg.1 ho).symm⟩

variable {w:Trine.Data} (h:Wind w f)
include h
theorem Wind.ray (hw:w.Roots) (hx:0<x) (hy:0<y) (ht:(field f).FirstHit (markRay w.q) (launch w.q x) (launch w.q y)):
    HasRay (field f) w.q x ∧ rayReturn (field f) w.q x=y:=by
  have he:=rayReturn_eq hy ht
  have ha (r:ℝ) (hr:0<r):((field f).eval (launch w.q r)).2≠0:=by
    rw [field_eval,h.move,Wind.launch_Q hw]
    exact mul_ne_zero h.sig_ne (mul_pos hr (center_level hw)).ne'
  exact ⟨⟨hx,he.symm ▸ hy,ha x hx,by rw [he];exact ha y hy,by rwa [he]⟩,he⟩
theorem Wind.avoids (hw:w.Roots) (hu:test w<0) (ht:Turns w) (hf:Lone f w.q):¬circuit w.f:=by
  intro hc
  obtain ⟨g⟩:=arc hw hu ht hc
  obtain ⟨G,hG,x,hx,hj,hs⟩:=hf.crosses h.hor
  have hr:=g.inside h hG.1.1 hj hx.1.pos
  have hh (y:ℝ) (hy:y∈Ioc x g.cut):HasRay (field f) w.q y ∧rayReturn (field f) w.q y<g.cut:=by
    obtain ⟨u,hu,hu',he⟩:=g.comes h hG.1.1 hG.2.2 hj hx.1.pos hy.1 hy.2
    obtain ⟨ha,hb⟩:=h.ray hw (hx.1.pos.trans hy.1) hu he
    exact ⟨ha,hb.trans_lt hu'⟩
  have ha (y:ℝ) (hy:y∈Icc x g.cut):HasRay (field f) w.q y:=by
    rcases hy.1.eq_or_lt with rfl|he
    · exact hx.1
    exact (hh _ ⟨he,hy.2⟩).1
  have he:=Excursion.upcross (f:=Confinement.delta (field f) w.q) hr
    (fun t ht=>((ha t ht).regular (h.base hw)).1.differentiableAt.sub differentiableAt_id)
    (fun t ht he=>hs t ⟨ha _ ht,he⟩) hx.2.ge
  exact (sub_neg.mpr (hh _ ⟨hr,le_rfl⟩).2).not_ge he.le
end Chambers.Skies.Median.Coast