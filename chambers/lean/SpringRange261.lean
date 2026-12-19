import SpringDepth261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
theorem positive (hg:(field p.make).PeriodicOrbit G) (hs:Surrounds G m) (he:(field p.make).eval m=0)
    (hy:0<m.2) {z:Plane} (hz:z∈G):0<z.2:=by
  have hw: (field p.make).T (1,0)=0:=by simp [field,Raw.make,Field.T,Field.quad,Poly.quad,Poly.eval]
  have hv:=rotation_aligned hg hs he Perko.Chart.frame hw hz
  have ht:0<m.2*z.2:=by
    simpa [field,Raw.make,FourCycles.Field.rotation,Poly.dx,Poly.tangent,Perko.Chart.frame] using hv
  exact pos_of_mul_pos_right ht hy.le
def sides (p:DoubleParams) (M N:ℝ):= (M=1 ∧ N=p.K ∧ p.V<0) ∨ (M=p.K ∧ N=1 ∧ p.U<0)
theorem limits {p:DoubleParams} (hp:p.regular) (hc:sides p M N) (hm:m.2∈Ioo 1 p.K)
    (hg:p.field.PeriodicOrbit G) (hs:Surrounds G m) (he:p.field.eval m=0) {a:Plane} (ha:a∈G):
    inside M N a.2:=by
  have hj:0<m.2:=zero_lt_one.trans hm.1
  have ht {z:Plane} (hz:z∈G):0<z.2:=positive (p:=pos p) hg hs he hj hz
  refine ⟨ht ha,?_⟩
  obtain ⟨z,hz,hz',⟨T,hT,hper⟩,rfl⟩:=hg
  let L:Loop p.chart.field:=⟨z,hz,hz',T,hT,hper⟩
  obtain ⟨s⟩:=Perko.Chart.frame.nonempty_span L p.chart.hor_T
  obtain ⟨g,hl,hu,_⟩:=p.graph_of_span hp L s (fun t=>ht (mem_range_self t)) hs he
  obtain ⟨t,rfl⟩:=ha
  have h₁:g.l≤(z t).2:=by rw [hl];simpa [Perko.Chart.frame,Frame.y,L,FourCycles.wedge] using s.lo t
  have h₂:(z t).2≤g.h:=by rw [hu];simpa [Perko.Chart.frame,Frame.y,L,FourCycles.wedge] using s.hi t
  rcases hc with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · have hw:g.h<p.K:=lt_of_not_ge fun hn=>h.not_ge (g.V_pos hp.1 hm.2 hn).le
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (h₂.trans_lt hw)) (sub_neg.mpr hp.1)
  have hw:1<g.l:=lt_of_not_ge fun hn=>h.not_ge (g.U_pos hp.1 hn hm.1).le
  exact mul_pos (sub_pos.mpr (hw.trans_le h₁)) (sub_pos.mpr hp.1)
end Chambers.Rock.Spring