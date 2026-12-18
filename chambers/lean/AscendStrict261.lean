import AscendLow261
import AscendSector261

/-! Remove the genericity exclusions for an indefinite chart
by varying q,C together while keeping the marked zero fixed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Chambers.Affine
variable {p : Params} {m : Plane}

def spreadA (p : Params) (z : Plane) := p.A*(1+2*z.1)/(1+2*p.q)
def spreadP (p : Params) (m z : Plane) : Params :=
  ⟨z.1,z.2,spreadA p z,p.e,
    p.j+(p.q-z.1)*m.1^2+(spreadA p z-p.A)*m.1+(p.C-z.2)*m.2^2⟩

theorem spread_eq (h : 1+2*p.q≠0) : spreadP p m (p.q,p.C)=p := by
  simp [spreadP,spreadA,h]
theorem spread_cont (h : 1+2*p.q≠0) :
    ContinuousAt (fun z => model (spreadP p m z)) (p.q,p.C) := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [model,spreadP,spreadA] <;> fun_prop (disch:=assumption)
theorem spread_eval {z : Plane} (hz : 1+2*z.1≠0) :
    vel (model (spreadP p m z)) m=vel (model p) m := by
  have he : spreadA p z/(1+2*z.1)=p.A/(1+2*p.q) := by
    unfold spreadA
    rw [mul_div_right_comm, mul_div_cancel_right₀ _ hz]
  ext <;> simp [vel,hom,model,spreadP,he]
  ring

theorem Stack.spread (s : Stack p m) (hf : model p∈U) (hp : 1+2*p.q≠0) :
    ∀ᶠ z in 𝓝 (p.q,p.C), Nonempty (Stack (spreadP p m z) m) := by
  have hc : Tendsto (fun z => model (spreadP p m z)) (𝓝 (p.q,p.C)) (𝓝 (model p)) := by
    simpa only [spread_eq hp] using (spread_cont (m:=m) hp).tendsto
  have hz := (evalu p m).symm.trans s.low.zero
  have ht := (Capture.upper (model p) hf).mark hf hz
  have hk : Continuous (fun z : Plane => 1+2*z.1) := by fun_prop
  have htr : Continuous (fun f => tr f m) := by unfold tr;fun_prop
  filter_upwards [(hc.prodMk_nhds tendsto_const_nhds).eventually ht,
    hk.continuousAt.eventually_ne hp,hc.eventually (htr.continuousAt.eventually_ne
      ((trace _ _).symm.trans_ne s.strong))] with z ht hk htr
  have he := (spread_eval (p:=p) (m:=m) hk).trans hz
  have hv := congrArg Prod.snd (ht he)
  simp only [sizes,model_field] at hv
  exact stack s.low.pos ((evalu _ _).trans he) ((trace _ _).trans_ne htr) (hv.symm ▸ s.count)

theorem Stack.low_index (s : Stack p m) (hf : model p∈U) (hp : p.indefinite) :
    p.q<1/3 := by
  by_contra! hn
  have ha := hp.1
  have hq := hp.2.2.1
  obtain ⟨Q,hQ,C,hC,hv⟩ := mem_nhds_prod_iff.mp (s.spread hf (by positivity))
  obtain ⟨v,hv₁,hv₂⟩ := ((show ∀ᶠ x in 𝓝[>] p.q, x∈Ioo p.q 1 from Ioo_mem_nhdsGT hp.2.2.2).and
    (show ∀ᶠ x in 𝓝[>] p.q,x∈Q from nhdsWithin_le_nhds hQ)).exists
  have hv' := hq.trans hv₁.1
  have hu : ∃ c∈C, 0<c ∧ c≠v/(1-2*v)^2 := by
    by_cases he : p.C=v/(1-2*v)^2
    · obtain ⟨c,hc,hc'⟩ := ((show ∀ᶠ c in 𝓝[>] p.C, p.C<c from eventually_mem_nhdsWithin).and
        (show ∀ᶠ c in 𝓝[>] p.C,c∈C from nhdsWithin_le_nhds hC)).exists
      exact ⟨c,hc',hp.2.1.trans hc,he ▸ hc.ne'⟩
    exact ⟨p.C,mem_of_mem_nhds hC,hp.2.1,he⟩
  obtain ⟨c,hc,hc',he⟩ := hu
  obtain ⟨z⟩ := hv (show (v,c)∈Q ×ˢ C from ⟨hv₂,hc⟩)
  have ht : (spreadP p m (v,c)).indefinite :=
    ⟨show 0<p.A*(1+2*v)/(1+2*p.q) by positivity,hc',hv',hv₁.2⟩
  exact z.high_false ht (hn.trans_lt hv₁.1) he

end Chambers.Ascend
