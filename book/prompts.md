
1. 按總論，集合，邏輯，代數，幾何，微積分，機率統計，設計章節
    * minilib 的每個檔案，都對應一章。
2. lean 程式和 tex 數學證明對照




請按照以下模式，寫一本教科書

檔案名稱如 

* 01.1-yyyyyy.md
...
* 05.3-yyyyyy.md
...
* xx.3-yyyyyy.md

yyyyyyy 是標題

（對於歷史事件，標題最好加上年份）

目錄寫在 README.md 中，如下

* 第1章-xxxxxx
    * [1.1-yyyyyyy](01.1-yyyyyy.md)
...
* 第5章-xxxxxx
    * [5.1-yyyyyyy](05.1-yyyyyy.md)

* 第n章-xxxxxx
    * [n.1-yyyyyyy](n.1-yyyyyy.md)

....

格式採用標準的 github markdown ，可以用 tex 與 mermaid.
tex 必須能在 github 上正確呈現。

$`...`$ 的前後必須有空格。意思是 _ $`x....x`$ _ 其中的 _ 代表空白，但是 x 不可以是空白。

要盡量寫出前因後果，互相的驅動關係。




