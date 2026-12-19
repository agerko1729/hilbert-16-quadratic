import SkiesWaveCompact261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel
open Jet.Patch (line line_zero extend)
variable {p C R:ℝ} {x y:Box}
theorem minus (x v:Box) (t:ℝ):line (line x v t) v (-t)=x:=by simp [line]
theorem steps (hc:0<C) (hy:Range p y) (hl:L p y<0):
    ∀ᶠu:Box×ℝ in 𝓝 (y,0),0<u.2→
      let z:=line u.1 (drive p y) u.2
      L p z<L p u.1 ∧ (Account p x u.1→Account p x z) ∧ (u.1∈area p C→z∈area p C):=by
  have ht:=move_near y (drive p y)
  have hv:Tendsto (fun u:Box×ℝ=>(line u.1 (drive p y) u.2,-u.2)) (𝓝 (y,0)) (𝓝 (y,0)):=by
    simpa only [neg_zero] using ht.prodMk_nhds (continuousAt_snd (p:=(y,(0:ℝ)))).tendsto.neg
  have h₁:=drops hy.cL hy.dL (hy.decay.trans (neg_neg_of_pos (hy.np hl.le)))
  have h₂:=drops (hy.cs hl.le) (hy.dSize hl.le) (hy.shrinking hl.le)
  filter_upwards [h₁,h₂,ht.eventually hy.near,hv.eventually (purify hc hy hl)] with u h₁ h₂ h₃ h₄ hu
  refine ⟨h₁ hu,?_,?_⟩
  · intro hg
    exact ⟨hg.first.trans (le_add_of_nonneg_right (mul_pos hu hy.left).le),
      (add_le_of_nonpos_right (mul_neg_of_pos_of_neg hu hy.middle).le).trans hg.second,
      hg.third.trans (le_add_of_nonneg_right (mul_pos hu hy.right).le),
      (h₁ hu).le.trans hg.rate,(h₂ hu).le.trans hg.speed⟩
  intro hp
  refine ⟨h₃,(h₁ hu).trans hp.2.1,?_⟩
  simp only [minus] at h₄
  exact h₄ (neg_neg_of_pos hu) hp.2.2 hp.2.1 h₃
theorem improves (hc:0<C) (hy:Range p y) (hl:L p y<0) (hr:y∈closure (reached p C x)):
    ∃z∈reached p C x,L p z<L p y:=by
  let v:=drive p y
  obtain ⟨U,hU,V,hV,h⟩:=mem_nhds_prod_iff.mp (steps (x:=x) hc hy hl)
  obtain ⟨a,b,⟨ha,hb⟩,hw⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  have hj:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 b:=Ioo_mem_nhdsGT hb
  have hh:Tendsto (line y v) (𝓝 0) (𝓝 y):=by simpa using (Jet.Patch.line_deriv y v).continuousAt.tendsto
  obtain ⟨t,ht,hu⟩:=(hj.and ((hh.eventually hy.near).filter_mono nhdsWithin_le_nhds)).exists
  have inc (z:Box) (hz:z∈U) (r:ℝ) (hr:r∈Ioc 0 t):=
    h (a:=(z,r)) ⟨hz,hw ⟨ha.trans hr.1,hr.2.trans_lt ht.2⟩⟩ hr.1
  have hv:L p (line y v t)<L p y:=(inc y (mem_of_mem_nhds hU) t ⟨ht.1,le_rfl⟩).1
  have he:ContinuousAt (fun z=>L p (line z v t)) y:=
    hu.cL.continuousAt.comp (f:=fun z=>line z v t) (by unfold line;fun_prop)
  obtain ⟨w,hw,hw',hv⟩:=((mem_closure_iff_frequently.mp hr).and_eventually
    ((show ∀ᶠ z in 𝓝 y,z∈U from hU).and (he.eventually_lt_const hv))).exists
  have hp:=hw.1.target_mem
  have hk:=extend hp ht.1 (fun s hs=>(inc w hw' s hs).2.2 hp)
  exact ⟨_,⟨hw.1.trans hk,(inc w hw' t ⟨ht.1,le_rfl⟩).2.1 hw.2⟩,hv⟩
theorem escape (hc:0<C) (hx:x∈area p C):
    ∃y∈closure (reached p C x),Base p y ∧ (Land (data p C y) ∨ Head (data p C y)):=by
  have hh:ContinuousOn (L p) (closure (reached p C x)):=fun _ h=>(enclose hx h).1.cL.continuousAt.continuousWithinAt
  obtain ⟨y,hy,hm⟩:=(bounded p C x).exists_isMinOn ⟨x,subset_closure (entered hx)⟩ hh
  obtain ⟨hr,hl,hv⟩:=enclose hx hy
  refine ⟨y,hy,hr,?_⟩
  have hu:test (data p C y)≤0:=by
    change k p*C-(k p-1)*(C+C*b y)≤0
    unfold k;linarith only [mul_le_mul_of_nonneg_left hv hc.le]
  rcases le_or_gt (t p y) 0 with ht|ht
  · exact .inl ⟨hr.roots hc,hr.weak hc,hu,by rw [hr.idH hc];exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le) ht⟩
  rcases le_or_gt (B p y) 0 with hb|hb
  · exact .inr ⟨hr.roots hc,hr.weak hc,hu,by rw [Base.idB];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hb⟩
  obtain ⟨z,hz,h₁⟩:=improves hc ⟨hr,ht,hb⟩ hl hy
  exact (h₁.not_ge (hm (subset_closure hz))).elim
end Chambers.Skies.Median.Coast.Wave