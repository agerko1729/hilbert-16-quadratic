import AscendBasinMarch261

/-! When the middle return remains regular, a negative
displacement above it is enough for a uniform positive tilt. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Shear
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {m : Plane} {s x J : ℝ}

theorem E_pos (h : 1<p.A) (hs : 0<s) (ht : s<1) : 0<ε p s := by
  unfold ε N A
  rw [sub_pos,lt_div_iff₀ hs,lt_div_iff₀ (mul_pos hs (zero_lt_one.trans h))]
  linarith only [ht,mul_pos (mul_pos hs (zero_lt_one.trans h)) (sub_pos.mpr ht)]

theorem uniform {X : Type*} {l : Filter X} {q : X → Params} {a : X → Plane} {r t : X → ℝ}
    (hp : Area p) (hc : Cross p m x) (hj : x<J) (hd : HasRay p.field m J) (hj' : δ p m J<0)
    (hq : Tendsto (fun i => code (q i)) l (𝓝 (code p))) (ha : Tendsto a l (𝓝 m))
    (hr : Tendsto r l (𝓝 x)) (ht : Tendsto t l (𝓝 1)) :
    ∀ᶠ i in l, t i<1 → (q i).C≥0 → tall (q i) (a i) J → δ (q i) (a i) (r i)=0 →
      (push (q i) (t i)).field.trace (send (q i) (t i) (a i))<0 →
      Tests (push (q i) (t i)) (send (q i) (t i) (a i)) (t i*r i) (t i*J) := by
  have hu : Tendsto (fun i => A (q i) (t i)) l (𝓝 p.A) := by
    simpa only [A,code,base,one_mul,add_sub_cancel] using ((ht.mul (hq.snd_nhds.fst_nhds.sub_const 1)).const_add 1)
  have hn : Tendsto (fun i => N (q i) (t i)) l (𝓝 1) := by
    have hh' := hu.div (ht.mul hq.snd_nhds.fst_nhds) (by simpa [code,base] using hp.pos.ne')
    change Tendsto (fun i => N (q i) (t i)) l (𝓝 (p.A/(1*p.A))) at hh'
    simpa [hp.pos.ne'] using hh'
  have he : Tendsto (fun i => ε (q i) (t i)) l (𝓝 0) := by simpa [ε] using (hn.div ht one_ne_zero).sub_const 1
  have hmove : Tendsto (fun i => code (push (q i) (t i))) l (𝓝 (code p)) := by
    have hQ := hq.fst_nhds.fst_nhds
    have hC := ((ht.div hn one_ne_zero).pow 2).mul hq.fst_nhds.snd_nhds
    have hE := ((ht.pow 2).div hn one_ne_zero).mul hq.snd_nhds.snd_nhds.fst_nhds
    have hT := ((hQ.const_mul 2).const_add 1).inv₀ hp.bank.ne'
    have hJ := (ht.pow 2).mul (hq.snd_nhds.snd_nhds.snd_nhds.add ((he.mul hq.snd_nhds.fst_nhds).mul hT))
    simpa [code,base,push,Params.t] using (hQ.prodMk_nhds hC).prodMk_nhds (hu.prodMk_nhds (hE.prodMk_nhds hJ))
  have hpos := ht.eventually (Ioi_mem_nhds zero_lt_one)
  have hβ := (params_cont (v:=code p) hp.toIndex hp.pos).2.1.tendsto.comp hmove
  have hmodel := (model_cont (v:=code p) hp.toIndex).tendsto.comp hq
  have ht' := ((hmodel.prodMk_nhds ha).prodMk_nhds hr).prodMk_nhds he
  have hw := ((hmodel.prodMk_nhds ha).prodMk_nhds (tendsto_const_nhds (x:=J))).prodMk_nhds he
  have h₀ : (field (model p)).eval m=0 := by rw [model_field];exact hc.zero
  have h₁ : HasRay (field (model p)) m x := by rw [model_field];exact hc.ray
  have h₂ : HasRay (field (model p)) m J := by rw [model_field];exact hd
  have hv := Shove.gain h₀ h₁ (by rw [model_field];exact (Saddle.chart p).ray_up hc.zero hc.pos hc.ray.pos)
    (by rw [model_field];exact hc.fix)
  have hd' : Shove.gap (((model p,m),J),0)<0 := by simpa [Shove.gap,model_field,δ] using hj'
  filter_upwards [ht'.eventually hv,ht'.eventually (Shove.valid h₀ h₁).2,
    hw.eventually (Shove.valid h₀ h₂).2,hw.eventually ((Shove.valid h₀ h₂).1.continuousAt.eventually_mem (Iio_mem_nhds hd')),
    hmove.eventually (Index.stays (v:=code p) hp.toIndex),
    hβ.eventually (Ioi_mem_nhds (hp.theta.trans hp.back)),hr.eventually (Ioo_mem_nhds hc.ray.pos hj),hpos]
    with i hv hx hy hz hidx hb hr hpos ht hC hi hr' htr
  obtain ⟨hw,ha,ht',u,_⟩ := hi
  have hA : 1<(q i).A := by linarith only [ha.large]
  have hE := E_pos hA hpos ht
  have h₁ : 0<Confinement.delta (F (q i) (t i)) (a i) (r i) := by
    have he := hv hE
    change Confinement.delta (field (model (q i))) _ _<_ at he
    rw [model_field,show Confinement.delta (q i).field (a i) (r i)=0 from hr'] at he
    exact he
  obtain ⟨_,hx⟩ := carry hA hpos hx
  obtain ⟨_,hy⟩ := carry hA hpos hy
  refine ⟨hidx,A_pos hA hpos,hb.le,image_zero hA hpos u.low.zero,?_,htr,?_,
    clear u hA hpos ht.le hw ht' hC,mul_lt_mul_of_pos_left hr.2 hpos,mul_pos hpos hr.1,?_,?_⟩
  · rw [coords];exact mul_pos (N_pos hA hpos) u.low.pos
  · rw [(image_data hA hpos _).1];exact mul_pos (sq_pos_of_pos hpos) (good_det u.good)
  · rw [hx];exact mul_pos hpos h₁
  rw [hy];exact mul_neg_of_pos_of_neg hpos hz

end Chambers.Ascend.Basin.Shear