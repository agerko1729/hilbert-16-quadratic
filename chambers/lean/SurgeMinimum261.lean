import SurgeRoots261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
variable {f:Coeff}
theorem closed (q C:ℝ):IsClosed {r|Area q C r}:=by
  by_cases he: -(1/2)<q ∧ q<0 ∧ 0<L q C
  · have ht:{r|Area q C r}={r|1-q≤ -q*K r}∩{r|0≤a r}∩{r|0≤b r}∩
       {r|(K r*L q C-(1-q)*q*b r)*(K r-1)^2≤K r*(-q*K r-(1-q))*a r}:=by
      ext u
      exact ⟨fun h=>⟨⟨⟨h.high,h.base⟩,h.zero⟩,h.gain⟩,fun h=>⟨he.1,he.2.1,he.2.2,h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
    rw [ht]
    refine (((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)
    all_goals (try unfold K); (try unfold a); (try unfold b); fun_prop
  rw [show {r|Area q C r}=∅ from eq_empty_iff_forall_notMem.mpr (fun _ h=>he ⟨h.lo,h.hi,h.left⟩)]
  exact isClosed_empty
theorem cost_cont:Continuous cost:=by unfold cost K a;fun_prop
theorem compact (q C d:ℝ):IsCompact {r|Area q C r ∧ cost r≤d}:=by
  refine (isCompact_Icc (a:=(0,0,0)) (b:=(d/L q C,d,d))).of_isClosed_subset
    ((closed q C).inter (isClosed_le cost_cont continuous_const)) ?_
  rintro v ⟨h,he⟩
  have hg:=h.price.trans he
  exact ⟨⟨h.k.le,h.base,h.zero⟩,(le_div_iff₀ h.left).mpr (h.key.le.trans hg),hg,h.bottom.le.trans hg⟩
structure Carries (f:Coeff) (q C:ℝ) (r:Slice) (m:Plane):Prop where
  area:Area q C r
  loaded:Corners.Loaded 2 (F q C r) m
  beyond:K r<m.2
  joined:JoinedIn U f (F q C r)
def trail (f:Coeff) (q C:ℝ):Set Slice:={u|∃m,Carries f q C u m}
theorem trailStart (hp:p.SmallRegion) (hf:Corners.Loaded 2 (model p) m) (hs:Sink p m):
    data p∈trail (model p) p.q p.C:=by
  have he:F p.q p.C (data p)=model p:=by rw [F,decode hp.hq hp.hp.1,mp]
  exact ⟨m,begin hp hs,he.symm ▸ hf,hs.1,he.symm ▸ JoinedIn.refl hf.live⟩
def fund (q:ℝ):=lift q+1/(-q)
def budget (q:ℝ) (r:Slice):=(a r+K r*fund q)*(K r-1)^4
theorem Area.lift (h:Area q C r):0<Surge.lift q:=div_pos (by linarith only [h.lo]) (sq_pos_of_pos h.T)
theorem Area.fund (h:Area q C r):0<Surge.fund q:=add_pos h.lift (one_div_pos.mpr (neg_pos.mpr h.hi))
theorem budget_cont (q:ℝ):Continuous (budget q):=by unfold budget K a;fun_prop
theorem sublevel (q C d:ℝ):IsCompact {r|Area q C r ∧ budget q r≤d}:=by
  refine (compact q C d).of_isClosed_subset ((closed q C).inter (isClosed_le (budget_cont q) continuous_const)) ?_
  rintro v ⟨h,he⟩
  exact ⟨h,(mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_pos h.k h.fund).le)
    (pow_nonneg (sub_pos.mpr h.zone).le 4)).trans he⟩
structure Min (f:Coeff) (q C:ℝ) (r:Slice):Prop where
  area:Area q C r
  near:r∈closure (trail f q C)
  le:∀ v∈trail f q C,budget q r≤budget q v
theorem minimum (hr:r∈trail f q C):∃u,Min f q C u:=by
  let d:=budget q r
  let Z:= {v|Area q C v ∧ budget q v≤d}∩closure (trail f q C)
  have hc:IsCompact Z:=(sublevel q C d).inter_right isClosed_closure
  have hh:r∈Z:=⟨⟨hr.choose_spec.area,le_rfl⟩,subset_closure hr⟩
  obtain ⟨v,hv,h⟩:=hc.exists_isMinOn ⟨r,hh⟩ (budget_cont q).continuousOn
  refine ⟨v,hv.1.1,hv.2,fun u hu=>?_⟩
  rcases le_total (budget q u) d with he|he
  · exact h ⟨⟨hu.choose_spec.area,he⟩,subset_closure hu⟩
  exact hv.1.2.trans he
end Chambers.Rock.Surge