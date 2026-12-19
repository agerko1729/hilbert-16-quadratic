import MarinaPulse261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
open FourCycles Ascend Confinement
open Ascend.Basin.Shove (coeff tilted tippedGap)
variable {y k l r u:ℝ}
def Two (F:FourCycles.Field) (m:Plane):Prop:=(hits F m).encard≤2
structure Grid (f:Coeff) (m:Plane):Prop where
  good:m∈(field f).good
  hor:(field f).T (1,0)=0
  up:∀ x>0,0<((field f).eval (launch m x)).2
  bend:Curved (field f) m
  bound:∀ᶠ t in 𝓝 (0:ℝ),Two (tilted f t) m
theorem Two.total {F:FourCycles.Field} (h:Two F m)
    (hx:x∈hits F m) (hy:y∈hits F m) (hr:r∈hits F m) (hn:x≠y):r=x ∨ r=y:=by
  by_contra! hh
  have h₁:({r,x,y}:Set ℝ)⊆hits F m:=insert_subset hr (pair_subset hx hy)
  have he:({r,x,y}:Set ℝ).encard≤2:=(encard_mono h₁).trans h
  rw [encard_insert_of_notMem (by simp [hh.1,hh.2]),encard_pair hn] at he
  norm_num at he
namespace Grid
variable (w:Grid f m)
include w
theorem now:Two (field f) m:=by simpa using w.bound.self_of_nhds
theorem less (hx:x∈hits (field f) m) (hy:y∈Ioc 0 x):HasRay (field f) m y:=by
  obtain ⟨Γ,he,hp⟩:=hx.1.orbit w.good.1 (sub_eq_zero.mp hx.2)
  have hm:launch m x∈Γ∩markRay m:=he.symm ▸ mem_singleton _
  exact disk_return hp.periodic (periodic_inside hp.periodic w.good w.hor hm.1)
    w.good.1 w.hor hx.1.pos hm.1 y hy
theorem section_sign (h:HasRay (field f) m l) (hl:pulse f m k (0,l)<0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),pulse f m k (t,l)<0:=by
  have hc:ContinuousAt (fun t=>pulse f m k (t,l)) 0:=
    (read w.good.1 h).continuousAt.comp (f:=fun t:ℝ=>(t,l)) (continuousAt_id.prodMk continuousAt_const)
  exact (hc.eventually_lt_const hl).filter_mono nhdsWithin_le_nhds
theorem die (hl:l<r) (h:∀ y∈Icc l r,HasRay (field f) m y)
    (hk:k≠0) (hi:∀ᶠ t in 𝓝[>] (0:ℝ),pulse f m k (t,l)*pulse f m k (t,r)<0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),∃ y∈Ioo l r,y∈hits (tilted f (k*t)) m:=by
  have hp:Tendsto (fun t:ℝ=>((f,m),k*t)) (𝓝[>] 0) (𝓝 ((f,m),0)):=by
    simpa using ((show Continuous (fun t:ℝ=>((f,m),k*t)) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [hp.eventually (Basin.Shove.band w.good.1 h),hi] with t ht hi
  have hv:Switch (tilted f (k*t)) m l r:=by
    refine ⟨hl,ht,?_⟩
    change (k*Rock.D _ _ _)*(k*Rock.D _ _ _)<0 at hi
    exact neg_of_mul_neg_right (by nlinarith only [hi]) (sq_nonneg k)
  exact hv.root (stationary w.good.1 _)
theorem block (hk:k≠0) (ha:l<x) (hb:x<r) (hx:x∈hits (field f) m)
    (h:∀ z∈Icc l r,HasRay (field f) m z) (hl:pulse f m k (0,l)<0)
    (hr:pulse f m k (0,r)<0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),hits (tilted f (k*t)) m⊆Ioo l r:=by
  have h₁:=w.section_sign (h l ⟨le_rfl,(ha.trans hb).le⟩) hl
  have h₂:=w.section_sign (h r ⟨(ha.trans hb).le,le_rfl⟩) hr
  have h₃:=opens w.good.1 hx (w.up _ hx.1.pos) hk
  have h₄:=w.die ha (fun _ hz=>h _ ⟨hz.1,hz.2.trans hb.le⟩) hk ((h₁.and h₃).mono fun _ hz=>mul_neg_of_neg_of_pos hz.1 hz.2)
  have h₅:=w.die hb (fun _ hz=>h _ ⟨ha.le.trans hz.1,hz.2⟩) hk ((h₃.and h₂).mono fun _ hz=>mul_neg_of_pos_of_neg hz.1 hz.2)
  have hp:Tendsto (fun t:ℝ=>k*t) (𝓝[>] 0) (𝓝 0):=by
    simpa using ((show Continuous (fun t:ℝ=>k*t) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [hp.eventually w.bound,h₄,h₅] with t ht hl hr y hy
  obtain ⟨u,hu,h₁⟩:=hl
  obtain ⟨v,hv,h₂⟩:=hr
  rcases ht.total h₁ h₂ hy (hu.2.trans hv.1).ne with rfl|rfl
  · exact ⟨hu.1,hu.2.trans hb⟩
  exact ⟨ha.trans hv.1,hv.2⟩
end Grid

end Chambers.Rock.Marina
