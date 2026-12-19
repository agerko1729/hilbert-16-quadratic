import SkiesCoastWalk261
import NeutralDense261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {f:Coeff} {p q r:Plane}
def reconstruct (f:Coeff) (p q r:Plane):=Data.castRow ⟨f 3,f 6,p.1,-distB f p q r,q.1,r.1⟩ (f 4)
theorem recovered (h:Three f p q r) (ha:Rect f):
    (reconstruct f p q r).Roots ∧ Pushes ((1,0),(0,f 6)) 0 (reconstruct f p q r).f f ∧
    act ((1,0),(0,f 6)) (reconstruct f p q r).q+0=q:=by
  obtain ⟨b,hb,he,hp,hq,hr,hf⟩ := FourRoots.extract ⟨ha,.inr ⟨h.k,h.high⟩⟩ h.angle h.k
    h.first h.second h.third h.order h.neg h.pos
  let w := Data.castRow b (f 4)
  have hw : w.Roots := Data.cast_roots _ _ hb
  have hm := hw.scale hb.angle
  have hs : w.F b.a=f := (Data.cast_field b (f 4) hb.angle).trans hf
  rw [hs,he] at hm
  have hk : f 3=w.k := by rw [←hf,hb.rectangle];rfl
  have hd : f 1=w.D := by
    have hv := congrArg (fun g:Coeff=>g 1) hf
    rw [hb.rectangle] at hv
    change b.data.d=f 1 at hv
    rw [←hv]
    simp [FourRoots.Row.data,Duet.Hyper.Data.d,Data.D,w,Data.castRow,show b.k≠0 from hw.posK.ne'];ring
  have h₁ : p.1= -w.A := by rw [←hp];simp [w,Data.castRow,FourRoots.Row.p,pt]
  have h₂ : q.1= -w.C := by rw [←hq];simp [w,Data.castRow,FourRoots.Row.q,pt]
  have h₃ : r.1=w.v := by rw [←hr];rfl
  have hB : distB f p q r=w.B := by
    unfold distB;rw [h₁,h₂,h₃,hk,hd,Data.D,mul_div_cancel_left₀ _ hw.posK.ne'];ring
  have he' : w.row b.a=b := Data.cast_id _ _
  have hu:reconstruct f p q r=w:=by
    unfold reconstruct
    rw [hk,←he,h₁,hB,h₂,h₃]
    change Data.castRow (w.row b.a) _=w
    rw [he']
  rw [hu]
  exact ⟨hw,hm,by rw [←he,Data.scale_q,he',hq]⟩

theorem restore (h:w.Roots):reconstruct w.f w.p w.q w.r=w:=by
  unfold reconstruct
  rw [h.k_id,start_dist h,h.shear,show w.f 6=1 from w.param 1,w.pole,w.zenith,w.mark]
  cases w with
  | mk k A B C v d => simp [Data.castRow,FourRoots.Row.T,Data.m,Data.N] <;>ring

theorem reassemble {F:ℝ→Coeff} {t:ℝ} (h:w.Roots) (ht:ContinuousAt F t) (hs:F t=w.f):
    ∃W:ℝ→Data,Data.Smooth W t ∧ W t=w ∧ (∀x,(W x).m=F x 6*F x 4) ∧
      ∀ᶠ x in 𝓝 t,Rect (F x) → (W x).Roots ∧ Pushes ((1,0),(0,F x 6)) 0 (W x).f (F x):=by
  have hg:Tendsto F (𝓝 t) (𝓝 w.f):=hs ▸ ht.tendsto
  have branch (x:Plane) (hx:x∈marks w.f):∃a:ℝ→Plane,
      ContinuousAt a t ∧ a t=x ∧ ∀ᶠ u in 𝓝 t,a u∈marks (F u):=by
    obtain ⟨a,ha⟩:=Zeros.branch_exists hx.1 hx.2.ne'
    have hh:Tendsto (a ∘ F) (𝓝 t) (𝓝 x):=ha.start ▸ ha.continuous.tendsto.comp hg
    have hq:(a ∘ F) t=x:=by rw [comp_apply,hs,ha.start]
    refine ⟨_,by unfold ContinuousAt;rw [hq];exact hh,hq,?_⟩
    filter_upwards [hg.eventually ha.solves,
      ((Zeros.det_continuous.tendsto (w.f,x)).comp (hg.prodMk_nhds hh)).eventually (lt_mem_nhds hx.2)] with u h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨p,hp,hp',hpz⟩:=branch _ h.marked.1
  obtain ⟨q,hq,hq',hqz⟩:=branch _ h.marked.2.1
  obtain ⟨r,hr,hr',hrz⟩:=branch _ h.marked.2.2
  have hh (j:Fin 12):ContinuousAt (fun x=>F x j) t:=(continuous_apply j).continuousAt.comp ht
  have hd:F t 3≠0:=by rw [hs,h.k_id];exact h.posK.ne'
  let W:=fun x=>reconstruct (F x) (p x) (q x) (r x)
  have he:W t=w:=by dsimp only [W];rw [hs,hp',hq',hr',restore h]
  refine ⟨W,?_,he,fun x=>Data.cast_m _ _,?_⟩
  · constructor <;>simp only [W,reconstruct,Data.castRow,FourRoots.Row.T,distB] <;>fun_prop
  have ha:Three (F t) (p t) (q t) (r t):=by rw [hs,hp',hq',hr'];exact three h
  filter_upwards [hpz,hqz,hrz,(hh 3).eventually_const_lt ha.k,(hh 5).eventually_lt_const ha.high,
    (hh 6).eventually_ne ha.angle,hp.fst.eventually_lt hq.fst ha.order,hq.fst.eventually_lt_const ha.neg,
    hr.fst.eventually_const_lt ha.pos] with u hp hq hr hk hh he ho hn hy hrect
  have hh:=recovered ⟨hk,hh,he,hp,hq,hr,ho,hn,hy⟩ hrect
  exact ⟨hh.1,hh.2.1⟩
end Chambers.Skies.Median.Coast