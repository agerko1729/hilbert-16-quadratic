import JettyInitial261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
def slopeSet (p : Params) (E : ℝ) : Set Base :=
  {v | v.1≤p.A ∧ E≤v.2.1 ∧ JoinedIn U (model p) (model (fit p v)) ∧
    Area (fit p v) ∧ ∃ b, (fit p v).field.trace b<0 ∧ Nonempty (Pair (fit p v) b)}

theorem compact_slopeSet (p : Params) (E : ℝ) : IsCompact (closure (slopeSet p E)) := by
  let K := |p.C+(1+p.q)*p.t^2| *(1+|p.A|)
  let M := Icc (2:ℝ) p.A ×ˢ (Icc E K ×ˢ Icc (0:ℝ) (K-E))
  have hM : IsCompact M := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc := hM.image (fill_cont p)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro v ⟨hv,he,_,ha,_⟩
  have hh := (fit p v).interpolate_e ha.pos ha.bank.ne'
  change v.2.1=(p.C+(1+p.q)*p.t^2)*(1-v.1)-(fit p v).β-(fit p v).α at hh
  have hl : 2<v.1 := ha.large
  have hk : (p.C+(1+p.q)*p.t^2)*(1-v.1) ≤ K := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
      constructor <;> linarith only [hl,hv,le_abs_self p.A])) (abs_nonneg _)
  have hb := ha.theta.trans ha.back
  refine ⟨(v.1,v.2.1,(fit p v).α),⟨⟨hl.le,hv⟩,⟨he,?_⟩,ha.alpha,?_⟩,from_area ha⟩
  · exact (by linarith only [hh,hk,hb,ha.alpha] : v.2.1≤K)
  exact (by linarith only [hh,hk,he,hb] : (fit p v).α≤K-E)


def bottom (p:Params):ℝ:=-(1+|p.A|)*(|p.C+(1+p.q)*p.t^2|+|p.θ*p.k/(-p.q)|)-1
theorem room {v:Base} (hq:p.q<0) (h:Area (fit p v)) (hv:v.1≤p.A):bottom p<v.2.1:=by
  let t:=fit p v
  have he:=t.interpolate_e h.pos h.bank.ne'
  have hp:0<1+t.A:=add_pos zero_lt_one h.pos
  have hk:0<t.k:=h.k_pos
  have ht:t.p<1:=(div_lt_one hp).mpr (by linarith)
  have hf:t.f t.p=(t.k-t.p)/((1+t.A)*t.k):=by
    change (1-t.A/(1+t.A))*(t.k-t.p)/t.k=(t.k-t.p)/((1+t.A)*t.k)
    field_simp;ring
  have hc:(t.β+t.α)*(t.k-t.p)≤t.θ*((1+t.A)*t.k):=by
    have hh:(t.β+t.α)*t.f t.p≤t.θ:=h.least hq
    rw [hf,←mul_div_assoc,div_le_iff₀ (mul_pos hp hk)] at hh
    exact hh
  have hh:-p.q≤t.k-t.p:=by change -p.q≤1-p.q-t.p;linarith
  have ha:0≤t.β+t.α:=add_nonneg (h.theta.trans h.back).le h.alpha
  have hl:t.β+t.α≤(1+t.A)*|p.θ*p.k/(-p.q)|:=by
    have hs: (t.β+t.α)*(-p.q)≤(1+t.A)*(p.θ*p.k):=by
      rw [show (1+t.A)*(p.θ*p.k)=t.θ*((1+t.A)*t.k) by change _=p.θ*((1+t.A)*p.k);ring]
      exact (mul_le_mul_of_nonneg_left hh ha).trans hc
    rw [←le_div_iff₀ (neg_pos.mpr hq),mul_div_assoc] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)
  have hv':t.A≤|p.A|:=hv.trans (le_abs_self p.A)
  let Z:=p.C+(1+p.q)*p.t^2
  have hX: -(1+|p.A|)*|Z|≤Z*(1-t.A):=by
    have hx:|1-t.A|≤1+|p.A|:=abs_le.mpr ⟨by linarith,by linarith [h.pos,abs_nonneg p.A]⟩
    have hu:=neg_abs_le (Z*(1-t.A))
    rw [abs_mul] at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hx (abs_nonneg Z)]
  have hh:=mul_le_mul_of_nonneg_right (show 1+t.A≤1+|p.A| by linarith) (abs_nonneg (p.θ*p.k/(-p.q)))
  change v.2.1=Z*(1-t.A)-t.β-t.α at he
  change -(1+|p.A|)*(|Z|+|p.θ*p.k/(-p.q)|)-1<v.2.1
  linarith only [he,hX,hl,hh]
end Chambers.Jetty