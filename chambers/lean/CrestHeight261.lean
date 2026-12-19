import CrestCone261
import TestPeriods261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}

open FourCycles (Surrounds)
variable {m:Plane}
theorem ceiling (hp:p.saddleRange) (hm:p.field.eval m=0) (hy:0<m.2) (hL:Surrounds (range L.z) m)
    (hs:p.field.eval s=0) (hu:m.2<s.2) : ∀ z∈range L.z,0<z.2 ∧ z.2<s.2:=by
  obtain ⟨d⟩:=FourCycles.Saddle.nonempty_twoArcs_of_range hp.1 hp.2.2.2 L hy hL
  obtain ⟨k⟩:=FourCycles.Saddle.hor.nonempty_span L (FourCycles.Saddle.hor_T p)
  have hi: (L.z k.b).2<s.2:= by
    by_contra! hn
    have hh: p.R s.2<0:=(FourCycles.Saddle.restoring_signs L hp.2.2.2 d.pos k m hL hm).2 s.2 ⟨hu,hn⟩
    rw [(Tests.data hp hs (hy.trans hu)).1] at hh
    exact (lt_irrefl 0) hh
  rintro _ ⟨t,rfl⟩
  have hl: (L.z t).2 ≤ (L.z k.b).2:=by
    simpa only [FourCycles.Perko.Chart.height] using! k.hi t
  exact ⟨d.pos t,hl.trans_lt hi⟩
theorem floor (hp:∀ z∈range L.z,0<z.2 ∧ |z.1|≤M) (hM:0<M):
    ∀ z∈range L.z,|p.A*p.t|/M≤z.2:=by
  obtain ⟨_,⟨t,rfl⟩,ht⟩:=L.compact.exists_isMinOn (range_nonempty _) continuous_snd.continuousOn
  have hl:IsLocalMin (fun u=>(L.z u).2) t:=Eventually.of_forall (fun u=>ht (mem_range_self u))
  have hx:=hl.hasDerivAt_eq_zero (L.ode t).snd
  rw [p.field_eval] at hx
  change (L.z t).1*(L.z t).2+p.A/(1+2*p.q)=0 at hx
  have hs:p.A*p.t= -((L.z t).1*(L.z t).2):=by
    simp only [Params.t,div_eq_mul_inv,one_mul] at hx ⊢
    linarith only [hx]
  obtain ⟨hy,hh⟩:=hp _ (mem_range_self t)
  intro z hz
  refine le_trans ?_ (ht hz)
  rw [div_le_iff₀ hM,hs,abs_neg,abs_mul,abs_of_pos hy,mul_comm _ M]
  exact mul_le_mul_of_nonneg_right hh hy.le
end Chambers.Crest