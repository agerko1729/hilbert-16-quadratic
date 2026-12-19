import SkiesBirchBreeze261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Trine
variable {u w:Data} {R T:ℝ}
def trip (b c:Plane) (T t:ℝ):Plane×ℝ:=((1-t) • b+t • c,T*t*(1-t))
@[simp] theorem trip_zero (b c:Plane) (T:ℝ):trip b c T 0=(b,0):=by simp [trip]
@[simp] theorem trip_end (b c:Plane) (T:ℝ):trip b c T 1=(c,0):=by simp [trip]
def Stopper (v:Deck) (p:Params) (R T:ℝ):=
    ∀b∈Metric.ball (bud p) R,∀t∈Icc 0 T,let u:=form (truck p b);Cool u∧v.Active u∧Focused.strength u<5∧Safe (heat v p (b,t))
theorem covers (h:v.Installed p w) (ht:Cool p) (hg:0≤grade p) (he:Focused.strength p<5):
    ∃R>0,∃T>0,Stopper v p R T:=by
  obtain ⟨T,hT,h₁⟩:=Motion.duration (breeze h ht hg he)
  obtain ⟨R,hR,hs⟩:=Metric.mem_nhds_iff.mp h₁
  exact ⟨R,hR,T,hT,hs⟩
theorem Stopper.trip {b c:Plane} (h:Stopper v p R T) (hT:0<T)
    (hb:b∈Metric.ball (bud p) R) (hc:c∈Metric.ball (bud p) R)
    (hu:v.Installed (form (truck p b)) u) (hh:Lifted 1 u)
    (hw:v.Installed (form (truck p c)) w) (hj:Lifted 1 w):Lane 1 u w:=by
  let G:=Birch.trip b c T
  let F:=heat v p ∘ G
  have hs:Continuous G:=by unfold G Birch.trip;fun_prop
  have hm(t)(ht:t∈Icc (0:ℝ) 1):v.Active (form (truck p (G t).1))∧Safe (F t):=by
    have hB:(G t).1∈Metric.ball (bud p) R:=convex_ball (bud p) R hb hc (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hA:(G t).2∈Icc 0 T:=by
      have hh:=mul_nonneg hT.le ht.1
      exact ⟨mul_nonneg hh (sub_nonneg.mpr ht.2),(mul_le_of_le_one_right hh (by linarith only [ht.1])).trans
        (mul_le_of_le_one_right hT.le ht.2)⟩
    have he:=h _ hB _ hA
    exact ⟨he.2.1,he.2.2.2⟩
  have h₀:F 0=(u.f,u.q):=by simp only [F,G,comp_apply,trip_zero,heat_eq (z:=(b,0)) hu,center_zero hu]
  have h₁:F 1=(w.f,w.q):=by simp only [F,G,comp_apply,trip_end,heat_eq (z:=(c,0)) hw,center_zero hw]
  have hr:ContinuousOn F (Icc 0 1):=fun t ht=>((heat_ct (hm t ht).1).comp hs.continuousAt).continuousWithinAt
  have hI:JoinedIn (Icc (0:ℝ) 1) 0 1:=((convex_Icc (0:ℝ) 1:Convex ℝ _).isPathConnected ⟨0,le_rfl,zero_le_one⟩).joinedIn _ ⟨le_rfl,zero_le_one⟩ _ ⟨zero_le_one,le_rfl⟩
  have hk(t)(ht:t∈Icc (0:ℝ) 1):∃w:Data,w.Roots∧Lifted 1 w∧F t=(w.f,w.q):=by
    rcases ht.1.eq_or_lt with rfl|ha
    · exact ⟨u,hu.h,hh,h₀⟩
    rcases ht.2.eq_or_lt with rfl|hd
    · exact ⟨w,hw.h,hj,h₁⟩
    obtain ⟨hl,hf⟩:=hm t ht
    obtain ⟨z,hz⟩:=hl.install
    have hp:0<(G t).2:=mul_pos (mul_pos hT ha) (sub_pos.mpr hd)
    have ho:=heat_eq (z:=G t) hz
    have hv:=at_roots hz.h (G t).2
    exact ⟨_,hv,hf _ hv ho.symm hz.south.le (at_pos hz.h hp),ho⟩
  have hl:=trace_path hI hr hk
  rwa [h₀,h₁,site_eq hu.h,site_eq hw.h] at hl
end Chambers.Skies.Median.Haven.Birch