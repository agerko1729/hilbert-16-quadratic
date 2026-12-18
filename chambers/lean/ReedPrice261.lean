import ReedPower261

/-! The power and unweighted restrictions
    both improve on the measured velocity. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
namespace Power
open ChamberTimeIntegral (Column)
open ChamberCoercive (Large Higher)
variable {b:Plane} {A e D T B τ:ℝ} {L:ℝ→ℝ} {X:Column}
theorem less (h:deriv L 0<0):∀ᶠ t in 𝓝[>] (0:ℝ),L t<L 0:=by
  have hh:0<deriv (fun t=>L 0-L t) 0:=by
    rw [((differentiableAt_of_deriv_ne_zero h.ne).hasDerivAt.const_sub _).deriv]
    exact neg_pos.mpr h
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos hh (sub_self (L 0))).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with t he ht
  rw [sub_zero,sign_pos (show 0<t from ht)] at he
  exact sub_pos.mp (sign_eq_one_iff.mp he)

theorem faster (h:DifferentiableAt ℝ L v.2.1) (hl:L v.2.1≤v.2.2.1) (he:deriv L v.2.1<e):Allows v L 1 e:=by
  let P(t:ℝ):=L (v.2.1+t)-t*e
  have hd:HasDerivAt P (deriv L v.2.1-e) 0:=by
    have ht:=h.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add v.2.1) (by simp)
    simpa [P,comp_def] using ht.fun_sub ((hasDerivAt_id' (0:ℝ)).mul_const e)
  filter_upwards [less (hd.deriv.trans_lt (sub_neg.mpr he))] with t ht
  simp only [P,add_zero,zero_mul,sub_zero] at ht
  rw [mul_one];linarith only [ht,hl]

theorem improves (h:(decode v).indefinite) (ho:Open v.1 v.2.1)
    (hh:charge τ v≤D) (hd:deriv (charge τ ∘ walk v X) 0<0):Allows v (cost v.1 D τ) X.A X.e:=by
  have ht:Tendsto (walk v X) (𝓝[>] 0) (𝓝 v):=tends v (vector X)
  filter_upwards [less hd,ht.eventually ho.near,ht.eventually (range_near h)] with t ht hi hk
  simp only [comp_apply,begin_walk] at ht
  have hg:=(strict hk hi).mp (ht.trans_le hh)
  have he:(walk v X t).1=v.1:=by simp [walk,vector]
  rw [he] at hg
  exact hg

def limit (b:Plane) (B T τ A:ℝ):=max (cost b B 0 A) (cost b (T^τ*B) τ A)
theorem Open.smooth (h:Open b A) (B T τ:ℝ):ContinuousAt (limit b B T τ) A:=
  (h.diff B 0).continuousAt.max (h.diff (T^τ*B) τ).continuousAt
@[simp] theorem raw (v:Site):charge 0 v=weight v:=by simp [charge]
theorem as_score (v:Site) (t j:ℝ):
    charge 0 ∘ walk v (ChamberTimeIntegral.step (decode v) t j)=ChamberPhysicalRank.score (decode v) t j:=by
  funext s
  rw [comp_apply,raw,weight,walk_eq]
  rfl
theorem as_power (v:Site) (t j τ:ℝ):
    charge τ ∘ walk v (ChamberTimeIntegral.step (decode v) t j)=
      (fun s=>(ChamberPhysicalRank.segment (decode v) t j s).A^τ*ChamberPhysicalRank.score (decode v) t j s):=by
  funext s
  rw [comp_apply,charge,weight,walk_eq]
  rfl
theorem before (ho:Open v.1 v.2.1) (hT:v.2.1<T) (hb:0<B) (hτ:0<τ) (hh:weight v≤B):charge τ v<T^τ*B:=
  (mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos ho.1 _).le).trans_lt
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow ho.1.le hT hτ) hb)
theorem joint {a e:ℝ} (hp:Allows v (cost v.1 B 0) a e) (hq:Allows v (cost v.1 (T^τ*B) τ) a e):
    Allows v (limit v.1 B T τ) a e:=(hp.and hq).mono fun _ h=>max_lt h.1 h.2

theorem restricts (h:(decode v).indefinite) (hd:Dry v) (ha:Large v.1.1 v.2.1)
    (hb:0<B) (hτ:0<τ) (hh:τ≤ChamberCoercive.time v.1.1 (theta v.1) B)
    (hg:T≤v.2.1 → Higher v.1.1 v.2.1 (theta v.1) B)
    (hw:limit v.1 B T τ v.2.1≤v.2.2.1):Restricts v (limit v.1 B T τ):=by
  have ho:=large ha
  obtain ⟨hl,hr⟩:=max_le_iff.mp hw
  have hf:charge 0 v≤B:=(compare h ho).mpr hl
  have hf':weight v≤B:=by rwa [raw] at hf
  have hp:charge τ v≤T^τ*B:=(compare h ho).mpr hr
  right;refine ⟨hd,?_,fun _=>⟨ha,?_⟩⟩
  · let e:=max (deriv (cost v.1 B 0) v.2.1) (deriv (cost v.1 (T^τ*B) τ) v.2.1)+1
    exact ⟨e,joint (faster (ho.diff ..) hl ((le_max_left ..).trans_lt (lt_add_one _)))
      (faster (ho.diff ..) hr ((le_max_right ..).trans_lt (lt_add_one _)))⟩
  intro t j hD
  let X:=ChamberTimeIntegral.step (decode v) t j
  have hi:deriv (charge 0 ∘ walk v X) 0<0:=by rw [as_score];exact hD.1
  apply joint (improves h ho hf hi)
  rcases lt_or_ge v.2.1 T with hA|hA
  · exact easy (ho.diff ..).continuousAt ((strict h ho).mp (before ho hA hb hτ hf')) _ _
  have hi:deriv (charge τ ∘ walk v X) 0<0:=by rw [as_power];exact hD.2 B τ (hg hA) hf' hh
  exact improves h ho hp hi
end Power
end Chambers.Sct.Jump.Reed
