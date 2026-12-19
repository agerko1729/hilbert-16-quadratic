import HingeOrePrice261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e q i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)
namespace Samples
variable {k:Bool}

def G (k:Bool) (z:ℝ×ℝ):=go k z.1 z.2
def Rw (k:Bool) (z:ℝ×ℝ):=((tar k z.1 z.2).make,tip k z.1 z.2)
theorem reg (k:Bool):Continuous (G k):=by
  apply continuous_pi
  intro i;fin_cases i <;>cases k <;>simp [G,go,cb,cw] <;>fun_prop
theorem reflect_reg (k:Bool):Continuous (Rw k):=by
  have ha:Continuous (fun z:ℝ×ℝ=>tip k z.1 z.2):=by cases k <;>simp [tip,Rock.offset,middle] <;>constructor <;>fun_prop
  have hb:=change_cont (M:=fun _=>frame k) continuous_const ha (reg k) (fun _=>(direct k).ne')
  have he(z:ℝ×ℝ):change (frame k) (tip k z.1 z.2) (G k z)=(tar k z.1 z.2).make:=
    (change_spec _ _ _ (direct k).ne').unique (pushes ..)
  simp only [he] at hb
  exact hb.prodMk ha
theorem near (k:Bool):∃ε>0,∀ᶠz in 𝓝 ((0,0):ℝ×ℝ),Right (G k z) ε:=by
  have h:=ground k
  have hh:=(pushes k 0 0).eigenvalues 0
  simp only [act_zero,zero_add,hot] at hh
  obtain ⟨ε,hε,hi⟩:=recruit (direct k) (good k) (hh.2.symm ▸ h.room.det) hh.1 (target_first k) (target_second k)
  refine ⟨ε,hε,?_⟩
  have ht:=(reflect_reg k).tendsto (0,0)
  filter_upwards [ht.eventually hi,ht.eventually (price (good k))] with z hi hm
  exact hi _ _ rfl (hm _ rfl (zero ..)) (pushes ..)
theorem gives (k:Bool):Proof (sign k):=by
  obtain ⟨ε,hε,hg⟩:=near k
  obtain ⟨r,hh⟩:=shoots (ground k) (hot k 0 0) (base_first k) (base_second k)
  have hr:0<r:=(hh.self_of_nhds (holds k 0 0).1).1
  let t:ℝ×ℝ:=(0,0)
  have hm:∀ᶠz in 𝓝 t,Land (G k z) ∧ High (G k z) r ∧ Right (G k z) ε:=by
    have ht:=(reg k).tendsto t
    filter_upwards [ht.eventually (ground k).near,ht.eventually hh,hg] with z h₁ h₂ h₃
    exact ⟨h₁ (holds ..),h₂ (holds ..).1,h₃⟩
  have hx:Tendsto (fun x:ℝ=>(x,(0:ℝ))) (𝓝[>] 0) (𝓝 t):=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  obtain ⟨i,hi,hu⟩:=((hx.eventually hm.eventually_nhds).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  let f:=go k i 0
  have hf:Land f:=hi.self_of_nhds.1
  have hd:=land.mp hf
  obtain ⟨h₁,h₂⟩:=side k hu
  refine ⟨_,_,_,_,hd,h₁,h₂,?_⟩
  apply flame (hd.dark h₂) ((focal ..).trans_lt h₂) hr hε
  have hy:Tendsto (fun y:ℝ=>(i,y)) (𝓝[>] 0) (𝓝 (i,0)):=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine (((reg k).tendsto (i,0)).comp hy).frequently ?_
  apply Eventually.frequently
  filter_upwards [hy.eventually hi,self_mem_nhdsWithin] with j hj hp
  exact ⟨holds ..,hj.2.1,(hot k i j).symm ▸ hp,hj.2.2⟩
end Samples
theorem dark_proved:Dark:=dark (Samples.gives true) (Samples.gives false)

end Ore

end Chambers.Hinge
