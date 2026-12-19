import AscendValeFleet261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Peak (tail tail_le)
open Shove (Key)
open FourCycles Confinement
open Shelf (grade)
variable {f : Coeff} {b : Bool}

def passage (z : Key) : ℝ := Confinement.delta (field z.1.1) z.1.2 z.2
def pace (z : Key) := fderiv ℝ passage z (0,1)

theorem passes (he : (field f).eval m=0) (hc : HasRay (field f) m r) :
    AnalyticAt ℝ passage ((f,m),r) ∧ ∀ᶠ v in 𝓝 ((f,m),r), HasRay (field v.1.1) v.1.2 v.2 := by
  have hk : AnalyticAt ℝ (fun z : Key => (z,(0:ℝ))) ((f,m),r) := analyticAt_id.prod analyticAt_const
  have hs := Shove.valid he hc
  have ht := hs.1.comp_of_eq hk rfl
  have h₀ : Shove.gap ∘ (fun z : Key => (z,(0:ℝ)))=passage := by
    funext z;simp [Shove.gap,passage]
  rw [h₀] at ht
  exact ⟨ht,by simpa using hk.continuousAt.eventually hs.2⟩

theorem road (he : p.field.eval m=0) (hc : HasRay p.field m r) :
    AnalyticAt ℝ passage ((model p,m),r) ∧ ∀ᶠ v in 𝓝 ((model p,m),r),HasRay (field v.1.1) v.1.2 v.2 :=
  passes (by rw [model_field];exact he) (by rw [model_field];exact hc)

theorem pace_eq (he : p.field.eval m=0) (hr : HasRay p.field m r) : pace ((model p,m),r)=deriv (δ p m) r := by
  have ht := (road he hr).1.differentiableAt.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r (model p,m)).prodMk (hasDerivAt_id' r))
  have hs : passage ∘ (fun s => ((model p,m),s))=δ p m := by
    funext x;simp only [Function.comp_apply,passage,model_field,δ]
  exact (hs ▸ ht.deriv).symm

theorem pace_cont (he : p.field.eval m=0) (hr : HasRay p.field m r) : ContinuousAt pace ((model p,m),r) := by
  have hd : ContDiffAt ℝ 1 passage ((model p,m),r) := (road he hr).1.contDiffAt
  exact (hd.continuousAt_fderiv (by decide)).clm_apply continuousAt_const

theorem Parcel.falls (g : Parcel) (hr : Cross g.chart g.src r)
    (ht : Tendsto (fun n => (g.nests n).c) tail (𝓝 r)) : deriv (δ g.chart g.src) r≤0 := by
  rw [←pace_eq hr.zero hr.ray]
  apply le_of_tendsto ((pace_cont hr.zero hr.ray).tendsto.comp (g.tail_lands.prodMk_nhds ht))
  apply Eventually.of_forall;intro n
  change pace ((model (g.v n),g.a n),(g.nests n).c)≤0
  rw [pace_eq (g.nests n).mid.zero (g.nests n).mid.ray]
  exact (slopes (g.nests n) (g.members n) (g.sink n)).2.1.le

theorem Harbor.falls (u : Harbor f b p) (hr : Cross p (vertex p) u.c) :
    deriv (δ p (vertex p)) u.c≤0 := by
  have ht : Cross u.chart u.src u.c := by rw [u.here,u.atV];exact hr
  have he := Parcel.falls u.toFleet.toParcel ht u.paths
  rwa [u.here,u.atV] at he

theorem Harbor.shrinks (u : Harbor f b p) (h : Mark p) (hf : Hopf.first (model p) (vertex p)=0) :
    u.c=0 := u.root.resolve_right fun ht => (h.rises hf ht).not_ge (u.falls ht)

theorem Harbor.expands (u : Harbor f b p) (h : Mark p) (hc : 0<u.c) : 0<grade p :=
  (grade_pos h).mpr (lt_of_le_of_ne h.nonneg (fun e => hc.ne' (u.shrinks h e.symm)))

def Contact (p : Params) := ∃ r,Cross p (vertex p) r ∧ deriv (δ p (vertex p)) r≤0

theorem Gate.contact (h : Gate f b p) (ht : Tight p) (hg : 0<grade p) : Contact p := by
  obtain ⟨u⟩ := h.arrive ht
  have hc := u.regular h.toMark hg
  exact ⟨u.c,hc,u.falls hc⟩

end Chambers.Ascend.Basin.Vale
